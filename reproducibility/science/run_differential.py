#!/usr/bin/env python3
"""Seeded scientific differential tests. No Internet; SymPy only for two optional suites."""
import argparse,json,sys,time,random,platform
from pathlib import Path
from collections import Counter
from independent_oracles import *
ROOT=Path(__file__).resolve().parents[2]/'researchforge_math/_engine'
sys.path.insert(0,str(ROOT))
from tools_m281 import crt,polynomial_modular as P,linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W,boolean_divisibility as B,observation as O,rooted_universal as U,rooted_factor as R,primecert as PC

def work(suite,n,seed):
    rng=random.Random(seed);start=time.monotonic();counts=Counter();statuses=Counter();failures=[]
    def record(i,**data):failures.append({'case':i,**data})
    if suite=='crt':
        def atom(d):
            k=rng.choice(('x','sum','diff','prod'));i=rng.randrange(d);j=i if k=='x' else rng.randrange(i,d);m=rng.choice([2,3,4,5,6,8,9,10,12]);return [[k,i,j],'mod',m,rng.randrange(m)]
        for i in range(n):
            d=rng.choice([1,2,2,3]);g=[atom(d) for _ in range(rng.randrange(5))];t=atom(d);y=rng.randrange(2)
            try:ref=crt_full(g,t,y,cap=18000)
            except Budget:counts['reference_budget']+=1;continue
            z=crt.check(g,t,y,cap=1000000);counts['cases']+=1;counts['assignments']+=ref['assignments'];statuses[z['status']]+=1
            if z['status']!=ref['status'] or not crt.verify(g,t,y,z):record(i,guards=g,target=t,truth=y,reference=ref,engine=z)
    elif suite=='polynomial':
        for i in range(n):
            d=rng.choice([1,2,2,3]);k=rng.randint(1,6);atoms=[]
            for j in range(k):
                m=rng.choice([2,3,4,5,6,8,9,10,12]);terms=[[rng.randint(-6,6),[rng.randrange(3) for _ in range(d)]] for _ in range(rng.randrange(5))];atoms.append({'modulus':m,'residue':rng.randrange(m),'terms':terms})
            q={'variables':d,'atoms':atoms}
            try:ref,sz=polynomial_full(q,25000)
            except Budget:counts['reference_budget']+=1;continue
            z=P.solve(q,cap=1000000);counts['cases']+=1;counts['assignments']+=sz;statuses[z['status']]+=1
            if z['status']!='COMPLETE' or set(z['global_patterns'])!=set(ref) or not P.verify(q,z):record(i,request=q,reference=sorted(ref),engine=z)
    elif suite=='affine':
        for i in range(n):
            kind=['linear','affine','weighted'][i%3];d=rng.randint(1,3);k=rng.randint(1,6);m={'linear':L,'affine':A,'weighted':W}[kind]
            q={'variables':d,'forms':[[rng.randint(-16,16) for _ in range(d+(kind=='affine'))] for _ in range(k)]} if kind!='weighted' else {'variables':d,'atoms':[{'form':[rng.randint(-8,8) for _ in range(d+1)],'power':rng.randint(1,4)} for _ in range(k)]}
            desc=affine_descriptors(kind,q);z=m.solve(q,seconds=15);statuses[z['status']]+=1
            if z['status']!='COMPLETE':counts['engine_unknown']+=1;continue
            counts['cases']+=1
            if not m.verify(q,z):record(i,request=q,error='native verify failed');continue
            ds,mins=m.recover(q,z);expected={a['pattern']:a['modulus'] for a in mins};observed={}
            for modulus in list(range(2,33))+[49,64,81,97,121,143,169,256,625,1024]:
                ref=affine_counts(desc,modulus);actual=m.exact_counts(ds,desc[0]*desc[2],k,modulus);counts['moduli']+=1;counts['pattern_counts']+=1<<k
                if ref!=actual:record(i,request=q,modulus=modulus,reference=ref,engine=actual);break
                if modulus<=32:
                    for p,c in enumerate(ref):
                        if c:observed.setdefault(p,modulus)
                if modulus<=6:
                    try:direct,sz=direct_counts(kind,q,modulus,cap=3000)
                    except Budget:pass
                    else:
                        counts['direct_vectors']+=sz
                        if ref!=[direct[p] for p in range(1<<k)]:record(i,request=q,modulus=modulus,error='direct enumeration discrepancy');break
            if observed!={p:m0 for p,m0 in expected.items() if m0<=32}:record(i,request=q,error='minimum prefix',reference=observed,engine=expected)
            for p,m0 in expected.items():
                counts['minimum_witness_counts']+=1
                if not affine_counts(desc,m0)[p]:record(i,request=q,error='unrealizable minimum',pattern=p,modulus=m0)
    elif suite=='monomial':
        for i in range(n):
            d=rng.choice([1,2,2]);k=rng.randint(2,5);q={'variables':d,'atoms':[[rng.randrange(5) for _ in range(d)]+[rng.randint(1,5)] for _ in range(k)]}
            try:local,glob,steps=monomial_local(q,cap=300000)
            except Budget:counts['reference_budget']+=1;continue
            z=B.solve(q,seconds=15);counts['cases']+=1;counts['vertices_attempted']+=steps;statuses[z['status']]+=1
            if z['status']!='COMPLETE' or set(z['local_patterns'])!=local or set(z['global_patterns'])!=glob or not B.verify(q,z):record(i,request=q,reference_local=sorted(local),reference_global=sorted(glob),engine=z)
    elif suite=='observe':
        for i in range(n):
            k=rng.randint(1,9);rows=[[rng.randrange(4) for _ in range(k)]+[rng.randrange(2)] for _ in range(rng.randint(2,100))];q={'features':[f'x{j}' for j in range(k)]+['y'],'target':'y','rows':rows};z=O.solve(q);bad,good=observed_subsets(q);counts['cases']+=1;counts['subsets']+=1<<k
            if not z['complete'] or z['refuted_feature_subsets']!=len(bad) or z['minimal_finite_distinguishers']!=good or not O.verify(q,z):record(i,request=q,engine=z,refuted=sorted(bad),minimal=good)
    elif suite=='rooted':
        for m in range(4,min(n,16)+1):
            ref,sz=actual_root_zero_counts(m);counts['labelings']+=sz
            for a in range(1,m-2):
                b=m-2-a;good=a in ref or b in ref;q={'a':a,'b':b};z=R.solve(q);counts['cases']+=1
                if U.decide(a,b)!=good or (z['status']=='ROOT_ZERO_EXISTS')!=good or not R.verify(q,z):record(m,request=q,reference=good,engine=z)
    elif suite=='prime':
        import sympy
        for i in range(n):
            v=(rng.randrange(2,10**7) if i%3 else int(sympy.nextprime(rng.randrange(2,10**9))))
            ref=bool(sympy.isprime(v));z=PC.prove(v,seconds=1);counts['cases']+=1
            if z is None:counts['unknown_prime' if ref else 'composite_no_certificate']+=1
            elif not ref or not PC.verify(v,z):record(i,value=v,reference=ref,engine=z)
            else:counts['certified_primes']+=1
    elif suite=='smith':
        import sympy
        from sympy.matrices.normalforms import smith_normal_form
        from sympy import ZZ,Matrix
        for i in range(n):
            d=rng.randint(1,6);h=rng.randint(1,8);a=[[rng.randint(-64,64) for _ in range(d)] for _ in range(h)]
            if i%5==0:a[-1]=a[0][:]
            if i%7==0:a=[row[:d-1]+[0] for row in a]
            s=smith_normal_form(Matrix(a),domain=ZZ);ref=[abs(int(s[j,j])) for j in range(min(h,d)) if s[j,j]];counts['cases']+=1
            try:z=L.smith(a,d);actual=L.smith_verify(a,d,z)
            except L.Limit:counts['engine_unknown']+=1;continue
            if actual!=ref:record(i,matrix=a,reference=ref,engine=z)
    else:raise ValueError(suite)
    return {'suite':suite,'requested':n,'seed':seed,'counts':dict(counts),'status_counts':dict(statuses),'failures':failures,'elapsed_seconds':round(time.monotonic()-start,3),'python':platform.python_version(),'finished':True}

def main():
    p=argparse.ArgumentParser();p.add_argument('suite',choices=['crt','polynomial','affine','monomial','observe','rooted','prime','smith']);p.add_argument('n',type=int);p.add_argument('seed',type=int);p.add_argument('output',type=Path);a=p.parse_args();r=work(a.suite,a.n,a.seed);a.output.write_text(json.dumps(r,indent=2));print(json.dumps({k:v for k,v in r.items() if k!='failures'}),flush=True);print('failures:',len(r['failures']),flush=True);return 1 if r['failures'] else 0
if __name__=='__main__':raise SystemExit(main())
