#!/usr/bin/env python3
"""M280: frozen, counterexample-guided exact integer conjecture search."""
import argparse
import itertools
import json
import math
import random
from collections import Counter
from pathlib import Path
from tools_m279 import campaign as C

SCHEMA = 'rf.m280.v1'
MAX_ROWS = 12000
MAX_ATOMS = 8000


def canonical(guards):
    """Exact integer conjunction normal form per expression; None is contradiction.

    Does not claim independence of distinct expressions, or full equivalence.
    Each guard is (expression, kind, value, residue), kinds lo/hi/mod.
    """
    states = {}
    for e, kind, v, r in guards:
        lo, hi, m, a = states.get(e, (None, None, 1, 0))
        if kind == 'lo':
            lo = v if lo is None else max(lo, v)
        elif kind == 'hi':
            hi = v if hi is None else min(hi, v)
        elif kind == 'mod':
            d = math.gcd(m, v)
            if (r-a) % d:
                return None
            q = v//d
            k = ((r-a)//d * pow(m//d, -1, q)) % q if q > 1 else 0
            a = (a+m*k) % (m*q)
            m *= q
        else:
            raise ValueError('bad guard')
        states[e] = lo, hi, m, a
    out = []
    for e, (lo, hi, m, a) in sorted(states.items()):
        if lo is not None:
            lo += (a-lo) % m
        if hi is not None:
            hi -= (hi-a) % m
        if lo is not None and hi is not None and lo > hi:
            return None
        if lo is not None:
            out.append((e, 'lo', lo, 0))
        if hi is not None:
            out.append((e, 'hi', hi, 0))
        if m > 1 and (lo is None or hi is None or lo != hi):
            out.append((e, 'mod', m, a))
    return tuple(out)


def expressions(d, t):
    ids = [i for i in range(d) if i != t]
    yield from [('x', i, i) for i in ids]
    for kind in ('sum', 'diff', 'prod', 'gcd'):
        yield from [(kind, i, j) for i, j in itertools.combinations(ids, 2)]
    yield from [('prod', i, i) for i in ids]


def value(e, row):
    k, i, j = e
    x, y = row[i], row[j]
    if k == 'x': return x
    if k == 'sum': return x+y
    if k == 'diff': return x-y
    if k == 'prod': return x*y
    if k == 'gcd': return math.gcd(x, y)
    raise ValueError('bad expression')


def holds(g, row):
    e, k, v, r = g
    x = value(e, row)
    if k == 'lo': return x >= v
    if k == 'hi': return x <= v
    if k == 'mod': return x % v == r
    raise ValueError('bad guard')


def read_request(q):
    names, rows, t, opt = C.parse(q)
    if len(rows) > MAX_ROWS or len(names) > 16:
        raise ValueError('M280 supports up to 12000 rows and 16 columns per split')
    if opt['limit'] * ((len(rows)+7)//8) > 160_000_000:
        raise ValueError('M280 observed-signature memory budget')
    return names, rows, t, opt


def mask(values, pred):
    b = bytearray((len(values)+7)//8)
    for i, x in enumerate(values):
        if pred(x): b[i//8] |= 1 << (i%8)
    return int.from_bytes(b, 'little')


class Corpus:
    def __init__(self, rows, t, scalar=False):
        self.rows = rows
        self.full = (1 << len(rows))-1
        self.target = mask(rows, lambda r: r[t] == 1)
        self.values = {}
        self.cache = {}
        self.scalar = scalar

    def guard(self, g):
        if g not in self.cache:
            e, k, v, r = g
            if self.scalar:
                result = mask(self.rows, lambda row: holds(g, row))
            else:
                if e not in self.values:
                    self.values[e] = [value(e, row) for row in self.rows]
                pred = (lambda x: x >= v) if k == 'lo' else (lambda x: x <= v) if k == 'hi' else (lambda x: x % v == r)
                result = mask(self.values[e], pred)
            if len(self.cache) >= 30000: self.cache.clear()
            self.cache[g] = result
        return self.cache[g]

    def premise(self, gs):
        p = self.full
        for g in gs: p &= self.guard(g)
        return p

    def evaluate(self, gs, y):
        p = self.premise(gs)
        bad = p & (self.target if y == 0 else self.full ^ self.target)
        return p, bad


def bank(rows, t, opt):
    """Round-robin across expression families, thresholds learned ONLY on training."""
    families = {}
    for e in expressions(len(rows[0]), t):
        vs = sorted(set(value(e, r) for r in rows))
        cuts = set(opt['thresholds']) | {vs[i*(len(vs)-1)//8] for i in range(9)}
        atoms = [(e, k, x, 0) for x in sorted(cuts) for k in ('lo', 'hi')]
        atoms += [(e, 'mod', m, r) for m in opt['moduli'] if m <= 16 for r in range(m)]
        random.Random(opt['seed'] + e[1]*97 + e[2]*193).shuffle(atoms)
        families[e] = iter(atoms)
    out = []
    while families and len(out) < MAX_ATOMS:
        for e in list(families):
            g = next(families[e], None)
            if g is None: del families[e]
            else: out.append(g)
            if len(out) == MAX_ATOMS: break
    return out


def propose(q, *, scalar=False):
    names, rows, t, opt = read_request(q)
    rng = random.Random(opt['seed'])
    c = Corpus(rows, t, scalar)
    atoms = bank(rows, t, opt)
    am = [c.guard(a) for a in atoms]
    seen = set(); laws = []; near = []; counts = Counter(); signatures = set()
    limit = opt['limit']
    def add(gs, y, origin):
        counts['attempts'] += 1
        gs = canonical(gs)
        if gs is None:
            counts['proved_contradictory_premises'] += 1
            return
        key = gs, y
        if key in seen:
            counts['canonical_duplicates'] += 1
            return
        seen.add(key)
        p, bad = c.evaluate(gs, y)
        support, violations = p.bit_count(), bad.bit_count()
        signatures.add((p, y))
        laws.append({'guards': gs, 'target': y, 'origin': origin, 'train_support': support,
                     'train_violations': violations, 'train_witness': C.first(bad)})
        good = support-violations
        if origin == 'grammar' and 0 < violations < good and good >= opt['min_support'] and len(gs) <= 3:
            near.append((-good, violations, len(gs), len(laws)-1))
    order = list(range(len(atoms))); rng.shuffle(order)
    grammar_budget = max(1, limit*4//5)
    for i in order:
        for y in (0, 1):
            if len(laws) >= grammar_budget: break
            add([atoms[i]], y, 'grammar')
        if len(laws) >= grammar_budget: break
    while len(laws) < grammar_budget and counts['attempts'] < limit*5:
        k = rng.choices([2, 3, 4], [6, 3, 1])[0]
        add(rng.sample(atoms, min(k, len(atoms))), rng.randrange(2), 'grammar')
    # Repair near misses on training only. Do not discard observational aliases.
    near.sort()
    for _, _, _, i in near[:200]:
        if len(laws) >= limit: break
        p, bad = c.evaluate(laws[i]['guards'], laws[i]['target'])
        good = p ^ bad
        ranked = sorted((-(m & good).bit_count(), j) for j, m in enumerate(am)
                        if not (m & bad) and (m & good).bit_count() >= opt['min_support'])
        used = set(); added = 0
        for _, j in ranked:
            if len(laws) >= limit or added >= 40: break
            sig = am[j] & p
            if sig in used: continue  # diversity heuristic, not logical equivalence
            used.add(sig)
            old = len(laws)
            add((*laws[i]['guards'], atoms[j]), laws[i]['target'], 'repair')
            added += len(laws)-old
    while len(laws) < limit and counts['attempts'] < limit*10:
        add(rng.sample(atoms, min(rng.randrange(2, 5), len(atoms))), rng.randrange(2), 'grammar')
    return {'schema': SCHEMA, 'training_sha256': C.digest(q), 'features': names, 'target': q['target'],
            'training_rows': len(rows), 'laws': laws, 'summary': {**counts, 'generated': len(laws),
            'train_observed_signatures': len(signatures), 'grammar_atoms': len(atoms),
            'repair_candidates': sum(l['origin'] == 'repair' for l in laws)}}


def freeze(q):
    return json.loads(json.dumps(propose(q)))


def audit(q, challenge, frozen, *, scalar=False):
    names, train, t, opt = read_request(q)
    cn, rows, ct, _ = read_request(challenge)
    if names != cn or t != ct: raise ValueError('schema mismatch')
    key = lambda r: r[:t]+r[t+1:]
    if {key(r) for r in train} & {key(r) for r in rows}:
        raise ValueError('challenge overlaps training feature vectors')
    if frozen['training_sha256'] != C.digest(q): raise ValueError('wrong frozen training digest')
    if len(frozen['laws']) * ((len(rows)+7)//8) > 160_000_000:
        raise ValueError('M280 challenge signature memory budget')
    c = Corpus(rows, t, scalar); counts = Counter(); results = []; signatures = set()
    # Independent scalar mask evaluation option; frozen structure must be replayed by verify.
    for l in frozen['laws']:
        gs = tuple((tuple(g[0]), *g[1:]) for g in l['guards']); y = l['target']
        p, bad = c.evaluate(gs, y); s, v = p.bit_count(), bad.bit_count()
        signatures.add((p, y))
        if l['train_violations']: status = 'REFUTED_TRAIN'
        elif v: status = 'REFUTED_CHALLENGE'
        elif not l['train_support'] or not s: status = 'NO_CROSS_SUPPORT'
        elif min(l['train_support'], s) < opt['min_support']: status = 'INSUFFICIENT_SUPPORT'
        else: status = 'SURVIVES_BOTH_CORPORA'
        counts[status] += 1
        results.append([status, s, v, C.first(bad)])
    return {'schema': SCHEMA, 'frozen_sha256': C.digest(frozen), 'challenge_sha256': C.digest(challenge),
            'scope': 'finite_feature_records_only', 'challenge_rows': len(rows), 'results': results,
            'summary': {'counts': dict(counts), 'challenge_observed_signatures': len(signatures),
                        'universal_proofs': 0}}


def verify(q, challenge, frozen, report):
    try:
        expected = propose(q, scalar=True)
        return C.digest(expected) == C.digest(frozen) and audit(q, challenge, frozen, scalar=True) == report
    except (ValueError, TypeError, KeyError, IndexError, OverflowError):
        return False


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode', choices=['freeze','audit','verify'])
    p.add_argument('training'); p.add_argument('--challenge'); p.add_argument('--frozen'); p.add_argument('--report'); p.add_argument('--output')
    a = p.parse_args(); load = lambda s: json.loads(Path(s).read_text())
    q = load(a.training)
    if a.mode == 'freeze': r = freeze(q)
    elif a.mode == 'audit': r = audit(q, load(a.challenge), load(a.frozen))
    else:
        ok = verify(q, load(a.challenge), load(a.frozen), load(a.report)); print({'verified': ok}); return 0 if ok else 2
    if a.output: Path(a.output).write_text(json.dumps(r, separators=(',', ':')))
    print(json.dumps(r['summary'], indent=2)); return 0


if __name__ == '__main__': raise SystemExit(main())
