#!/usr/bin/env python3
"""Independent stress suites focused on degeneracy, contradictions and scope.
Every finite result is scoped to the explicit grammar/domain; unknown is separate.
"""
import argparse,json,sys,time,math,random,itertools
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math import scientific_reference as R
from tools_m281 import crt,boolean_divisibility as B,prime_layers as P,affine_divisibility as A,weighted_divisibility as W,threshold as T,ideal_divisibility as I,asymptotic as S
from tools_m277 import cuts

def run(suite,n):
    seed=402691;rng=random.Random(seed);c=Counter();fail=[];start=time.monotonic()
    def mismatch(q,z,ref):
        if len(fail)<30:fail.append({'request':q,'native':z,'reference':ref})
        c['discrepancies']+=1
    if suite=='crt-exhaustive':
        # All distinct one/two-premise sequents over five expressions and
        # all residues modulo 2,3,4. Independent domain Z/12Z x Z/12Z.
        atoms=[[[k,i,j],'mod',m,r] for k,i,j in [('x',0,0),('x',1,1),('sum',0,1),('diff',0,1),('prod',0,1)] for m in (2,3,4) for r in range(m)]
        rows=list(itertools.product(range(12),repeat=2));full=set(range(len(rows)));sets=[{i for i,row in enumerate(rows) if R.crt_atom(g,row)} for g in atoms]
        for gs in itertools.chain([()],itertools.combinations(range(len(atoms)),1),itertools.combinations(range(len(atoms)),2)):
            good=full.copy()
            for i in gs:good &= sets[i]
            guards=[atoms[i] for i in gs]
            for j,t in enumerate(atoms):
                for y in (0,1):
                    premise=good;bad=premise-sets[j] if y else premise&sets[j];expected='REFUTED_INTEGER_SEQUENT' if bad else 'PROVED_PERIODIC_SEQUENT' if premise else 'PROVED_VACUOUS_SEQUENT';z=crt.check(guards,t,y,cap=1000000);c['cases']+=1;c[expected]+=1
                    if z['status']!=expected or not crt.verify(guards,t,y,z):mismatch({'guards':guards,'target':t,'truth':y},z,expected)
            if c['cases']%4500==0:print('progress',c['cases'],flush=True)
    elif suite=='monomial-exhaustive':
        atoms=[list(a)+[e] for a in itertools.product(range(3),repeat=2) for e in (1,2)]
        for k in (1,2,3):
            for aa in itertools.combinations(atoms,k):
                q={'variables':2,'atoms':list(aa)};local,glob,_=R.monomial_arrangement(q);ref,ranks,details=R.monomial_minima(q);z=B.solve(q);c['cases']+=1
                if z['status']!='COMPLETE':c['unknown']+=1;continue
                m=P.solve(q,z);c['patterns']+=len(glob);c['local_patterns']+=len(local)
                if set(z['local_patterns'])!=local or set(z['global_patterns'])!=glob or not B.verify(q,z) or m['status']!='COMPLETE' or {x['pattern']:x['modulus'] for x in m['minima']}!=ref or not P.verify(q,z,m):mismatch(q,z,{'local':sorted(local),'global':sorted(glob),'minima':ref})
    elif suite=='affine-exhaustive':
        forms=[list(v) for v in itertools.product(range(-2,3),repeat=2)]
        for i,fs in enumerate(itertools.combinations_with_replacement(forms,3)):
            q={'variables':1,'forms':list(fs)};ref,details=R.complete_affine_minima('affine',q,cap=300000);z=A.solve(q);c['cases']+=1;c['patterns']+=len(ref)
            if z['status']!='COMPLETE':c['unknown']+=1;continue
            if {x['pattern']:x['modulus'] for x in z['minima']}!=ref or not A.verify(q,z):mismatch(q,z,ref)
            if i%500==0:print('progress',i,flush=True)
    elif suite=='weighted-targeted':
        for i in range(n):
            d=rng.choice([1,2,3]);k=rng.randint(3,6);base=[rng.choice([-64,-32,-16,-6,-3,-1,0,1,2,3,6,16,32,64]) for _ in range(d+1)];atoms=[]
            for j in range(k):
                f=base[:] if j%3==0 else [rng.choice([-64,-32,-16,-6,-3,-1,0,1,2,3,6,16,32,64]) for _ in range(d+1)]
                if j%4==0:f=[a if rng.randrange(2) else 0 for a in f]
                atoms.append({'form':f,'power':rng.randint(1,8)})
            q={'variables':d,'atoms':atoms}
            try:ref,details=R.complete_affine_minima('weighted',q,cap=2_000_000)
            except R.Budget:c['reference_budget']+=1;continue
            z=W.solve(q,seconds=10);c['cases']+=1;c['patterns']+=len(ref)
            if z['status']!='COMPLETE':c['unknown']+=1;continue
            if {x['pattern']:x['modulus'] for x in z['minima']}!=ref or not W.verify(q,z):mismatch(q,z,ref)
            if i%100==0:print('progress',i,flush=True)
    elif suite=='cuts':
        for i in range(n):
            d=rng.randint(1,3);limit=rng.randint(2,5);rows=[]
            for j in range(d):
                u=[int(k==j) for k in range(d)];rows.extend([u+[-limit],[-a for a in u]+[-limit]])
            for _ in range(rng.randint(0,8)):rows.append([rng.randrange(-8,9) for _ in range(d)]+[rng.randrange(-16,17)])
            if i%5==0:
                # Parity/lattice contradictions with nonempty real relaxation.
                v=[2]+[0]*(d-1);rows += [v+[1],[-x for x in v]+[-1]]
            goal=[rng.randrange(-8,9) for _ in range(d)]+[rng.randrange(-20,21)];q={'variables':d,'assumptions':rows,'goals':[goal]}
            z=cuts.solve(q);c['cases']+=1;c[z['status']]+=1;bad=None
            for v in itertools.product(range(-limit,limit+1),repeat=d):
                c['vectors']+=1
                if all(sum(a*b for a,b in zip(r[:-1],v))>=r[-1] for r in rows) and sum(a*b for a,b in zip(goal[:-1],v))<goal[-1]:bad=v;break
            expected='REFUTED' if bad is not None else 'PROVED'
            if z['status']=='UNKNOWN':continue
            ok,_=R.linear_tree_check({'sequent':q,'result':z,'arithmetic_verified':True});c['independent_trees_or_witnesses']+=1
            if z['status']!=expected or not ok or not cuts.verify(q,z):mismatch(q,z,{'expected':expected,'witness':bad})
            if i%100==0:print('progress',i,flush=True)
    elif suite=='threshold':
        for i in range(n):
            xs=sorted(rng.sample(range(-20,21),rng.randint(3,14)));rows=[[x,rng.randrange(2)] for x in xs]
            if len({r[1] for r in rows})<2:rows[-1][1]=1-rows[0][1]
            conflict=i%8==0
            if conflict:rows.append([rows[0][0],1-rows[0][1]])
            degree=rng.randint(1,10);q={'rows':rows,'degree':degree};alt=sum(a[1]!=b[1] for a,b in zip(rows,rows[1:]));expected='REFUTED_POLYNOMIAL_THRESHOLD_CLASS' if conflict or degree<alt else 'FINITE_SEPARATOR';z=T.solve(q,seconds=2);c['cases']+=1;c[z['status']]+=1
            if z['status'].startswith('UNKNOWN'):continue
            if z['status']!=expected or not T.verify(q,z):mismatch(q,z,expected)
            if i%100==0:print('progress',i,flush=True)
    elif suite=='ideal':
        for i in range(n):
            d=1 if i%3 else 2
            def poly():return [[rng.randint(-4,4),[rng.randrange(3) for _ in range(d)]] for _ in range(rng.randint(1,3))]
            a=poly();b=poly();ps=[{'polynomial':a,'power':1},{'polynomial':b,'power':1}]
            if i%3==0:g=a+b;expected='PROVED_POLYNOMIAL_DIVISIBILITY'
            elif i%3==1:g=[[1,[0]*d]];ps=[{'polynomial':[[1,[1]+[0]*(d-1)]],'power':1}];expected='REFUTED_POLYNOMIAL_DIVISIBILITY'
            else:g=poly();expected=None
            q={'variables':d,'premises':ps,'goal':{'polynomial':g,'power':1},'degree':4,'extra_weight':1};z=I.solve(q,seconds=0.25,node_cap=2500);c['cases']+=1;c[z['status']]+=1
            if z['status'].startswith('UNKNOWN'):continue
            ok,info=R.ideal_identity_check(q,z,cap=500000)
            if not ok or not I.verify(q,z) or (expected and z['status']!=expected):mismatch(q,z,expected or 'identity or witness mismatch');continue
            if z['status']=='PROVED_POLYNOMIAL_DIVISIBILITY':
                for m in range(2,10):
                    for v in itertools.product(range(m),repeat=d):
                        c['vectors']+=1
                        def val(a):return sum(co*math.prod(x**k for x,k in zip(v,e)) for co,e in a)
                        if all(val(a['polynomial'])%m==0 for a in ps) and val(g)%m: mismatch(q,z,{'modulus':m,'row':v});break
            if i%100==0:print('progress',i,flush=True)
    else:raise ValueError(suite)
    return {'suite':suite,'seed':seed,'requested':n,'counts':dict(c),'failures':fail,'elapsed_seconds':round(time.monotonic()-start,3),'complete':True}

def main():
    p=argparse.ArgumentParser();p.add_argument('suite');p.add_argument('n',type=int);p.add_argument('out',type=Path);a=p.parse_args();r=run(a.suite,a.n);a.out.write_text(json.dumps(r,indent=2));print(r,flush=True);return bool(r['failures'])
if __name__=='__main__':raise SystemExit(main())
