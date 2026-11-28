#!/usr/bin/env python3
"""Universal periodic sequents on integer coordinates via finite residue classes.

The target is a user-declared modular atom and truth value, not an inferred
interpretation of a feature column. No solver or theorem prover is required.
"""
import argparse
import itertools
import json
import math
from pathlib import Path
import rf_m280 as M
from tools_m279 import campaign as C


def atom(raw):
    e, kind, modulus, residue = raw
    k, i, j = e
    if k not in ('x','sum','diff','prod') or type(i) is not int or type(j) is not int or not 0 <= i <= j < 16 or (k=='x' and i!=j):
        raise ValueError('not a supported periodic polynomial expression')
    if kind!='mod' or type(modulus) is not int or type(residue) is not int or not 2<=modulus or not 0<=residue<modulus:
        raise ValueError('not a modular atom')
    return (k,i,j),kind,modulus,residue


def check(guards, target, y, cap=100000):
    if type(y) is not int or y not in (0,1) or type(cap) is not int or not 1<=cap<=1000000:
        raise ValueError('bad target truth or cap')
    try:
        gs=tuple(atom(g) for g in guards); t=atom(target)
    except (TypeError, ValueError):
        return {'status':'UNSUPPORTED'}
    ids=sorted({i for g in (*gs,t) for i in g[0][1:]}); period=math.lcm(*(g[2] for g in (*gs,t)))
    size=period**len(ids)
    if size>cap:return {'status':'UNKNOWN_BUDGET','residue_classes':size,'period':period}
    support=0; row=[0]*(max(ids)+1)
    for digits in itertools.product(range(period),repeat=len(ids)):
        for i,x in zip(ids,digits):row[i]=x
        if not all(M.holds(g,row) for g in gs):continue
        support+=1
        if M.holds(t,row)!=bool(y):
            return {'status':'REFUTED_INTEGER_SEQUENT','period':period,'residue_classes':size,'witness':{str(i):row[i] for i in ids}}
    return {'status':'PROVED_PERIODIC_SEQUENT' if support else 'PROVED_VACUOUS_SEQUENT',
            'period':period,'residue_classes':size,'support':support,'coordinates':ids}


def batch(q,frozen,audit_report,target,limit=1000,cap=100000):
    if type(limit) is not int or not 1<=limit<=10000: raise ValueError('bad limit')
    t=atom(target); names,rows,col,_=M.read_request(q)
    if any(i>=len(names) or i==col for i in t[0][1:]):raise ValueError('target must depend on non-target coordinates')
    if any(M.holds(t,r)!=bool(r[col]) for r in rows):raise ValueError('interpretation disagrees with training records')
    if C.digest(frozen)!=audit_report['frozen_sha256'] or frozen['training_sha256']!=C.digest(q):raise ValueError('digest mismatch')
    candidates=[]
    for i,(law,result) in enumerate(zip(frozen['laws'],audit_report['results'])):
        if result[0]!='SURVIVES_BOTH_CORPORA':continue
        try:gs=[atom(g) for g in law['guards']]
        except (TypeError,ValueError):continue
        if any(j>=len(names) or j==col for g in gs for j in g[0][1:]):continue
        candidates.append((len(gs),-min(law['train_support'],result[1]),i))
    candidates.sort(); out=[]
    for _,_,i in candidates[:limit]:
        law=frozen['laws'][i];out.append({'law':i,**check(law['guards'],target,law['target'],cap)})
    from collections import Counter
    return {'schema':'rf.m280.periodic.v1','scope':'literal_integer_modular_sequents_only','frozen_sha256':C.digest(frozen),
            'audit_sha256':C.digest(audit_report),'target_atom':target,'limit':limit,'cap':cap,'eligible':len(candidates),
            'results':out,'counts':dict(Counter(r['status'] for r in out))}


def verify(q,frozen,audit_report,report):
    try:return C.digest(batch(q,frozen,audit_report,report['target_atom'],report['limit'],report['cap']))==C.digest(report)
    except (TypeError,ValueError,KeyError,IndexError):return False


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['batch','verify']);p.add_argument('training');p.add_argument('frozen');p.add_argument('audit');p.add_argument('target_or_report');p.add_argument('--limit',type=int,default=1000);p.add_argument('--cap',type=int,default=100000);p.add_argument('--output');a=p.parse_args()
    load=lambda s:json.loads(Path(s).read_text());q,f,r,t=map(load,[a.training,a.frozen,a.audit,a.target_or_report])
    if a.mode=='verify':ok=verify(q,f,r,t);print({'verified':ok});return 0 if ok else 2
    out=batch(q,f,r,t,a.limit,a.cap)
    if a.output:Path(a.output).write_text(json.dumps(out,separators=(',',':')))
    print(out['counts']);return 0
if __name__=='__main__':raise SystemExit(main())
