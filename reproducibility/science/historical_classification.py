"""Independent exhaustive classification relative to four stored banks.
Counts partial truth assignments by marginalizing an exact 2^k indicator table.
Does not use native classify_implications or assert bank validity independently.
"""
import argparse,json,itertools,time
from pathlib import Path
from collections import Counter

def audit_one(bank):
    q=bank['request'];r=bank['report'];z=bank['discovery'];ps=set(r.get('global_patterns',r.get('patterns')));k=len(q.get('atoms',q.get('forms')));power=[3**j for j in range(k)];size=3**k
    # ternary digit 0=unknown, 1=false, 2=true. Each pattern contributes
    # once to every projection, exactly 2^k cells (not bitset search).
    marg=[0]*size
    for mask in ps:
        selected=[power[j]*(2 if mask>>j&1 else 1) for j in range(k)]
        states=[0]
        for x in selected:states += [v+x for v in states]
        for v in states:marg[v]+=1
    counts=Counter();minimal=set();num=0
    for idx in range(size):
        digs=[];v=idx
        for _ in range(k):digs.append(v%3);v//=3
        n=marg[idx]
        for j,y in enumerate(digs):
            if y:continue
            for bit in (0,1):
                num+=1;opposite=2-bit
                if not n:counts['VACUOUS']+=1
                elif marg[idx+opposite*power[j]]:counts['REFUTED']+=1
                else:
                    counts['PROVED_NONVACUOUS']+=1
                    if all(marg[idx+opposite*power[j]-v*power[i]]>0 for i,v in enumerate(digs) if v):
                        gs=tuple((i,v-1) for i,v in enumerate(digs) if v);minimal.add((gs,(j,bit),n))
    stored={(tuple(map(tuple,a['premise'])),tuple(a['target']),a['support_patterns']) for a in z['stored_minimal']}
    # Verify each reported counterpattern is in bank and satisfies premise but not conclusion.
    refutations=all(a['counterpattern'] in ps and all(bool(a['counterpattern']&(1<<j))==bool(v) for j,v in a['premise']) and bool(a['counterpattern']&(1<<a['target'][0]))!=bool(a['target'][1]) for a in z['refutation_examples'])
    return {'candidates':num,'counts':dict(counts),'minimal':len(minimal),'stored_minimal':len(stored),'patterns':len(ps),'stored_refutation_examples':len(z['refutation_examples']),'match':num==z['candidate_count'] and dict(counts)==z['counts'] and len(minimal)==z['minimal_count'] and len(stored)==min(len(minimal),z['max_laws']) and len(stored)==len(z['stored_minimal']) and stored<=minimal and refutations}

def main():
    p=argparse.ArgumentParser();p.add_argument('evidence',type=Path);p.add_argument('output',type=Path);a=p.parse_args();start=time.monotonic();r={n:audit_one(json.loads((a.evidence/(n+'_bank.json')).read_text())) for n in ('boolean','linear','affine','weighted')};o={'scope':'classification relative to supplied truth-pattern sets only','banks':r,'total_candidates':sum(x['candidates'] for x in r.values()),'all_match':all(x['match'] for x in r.values()),'elapsed_seconds':round(time.monotonic()-start,3)};a.output.write_text(json.dumps(o,indent=2));print(o);return not o['all_match']
if __name__=='__main__':raise SystemExit(main())
