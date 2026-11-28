"""Independent structural, interpolation, and Boolean synthesis contrast."""
import argparse,json,sys,time,random,math
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math import scientific_reference as R
from tools_m281 import asymptotic as S,rooted as T,primecert as P,concepts as C,boolean_divisibility as B,affine_divisibility as A,polynomial_modular as M
from sympy import nextprime,isprime

def main():
    p=argparse.ArgumentParser();p.add_argument('suite');p.add_argument('output',type=Path);a=p.parse_args();rng=random.Random(29204);c=Counter();fail=[];t=time.monotonic()
    def bad(q):
        c['discrepancies']+=1
        if len(fail)<20:fail.append(q)
    if a.suite=='orbit':
        for m in range(4,351):
            ps,w=R.orbit_counts(m,100_000_000);ds=R.direct_divisors(m,R.Work(100000));f=R.t6_counts(m,ds);expected={k for k in range(1,m-2) if f(k)};native=set(T.possible(m));c['moduli']+=1;c['oriented_leaf_counts']+=m-3;c['work']+=w
            if ps!=native or ps!=expected:bad({'m':m,'reference':sorted(ps),'native':sorted(native),'T6':sorted(expected)})
            if m%25==0:print('progress',m,flush=True)
    elif a.suite=='rays':
        for _ in range(2500):
            d=rng.randint(1,4);rays=[{'slope':[rng.randint(-8,8) for _ in range(d)],'offset':[rng.randint(-8,8) for _ in range(d)]} for i in range(2)]
            mods=rng.sample([2,3,4,5,6,7,8,9,10,11,12],rng.randint(0,3));L=math.lcm(*mods,1)
            # Half the cases have guaranteed residue collisions; include
            # polynomials vanishing identically, cancellation and high degree.
            if _%2==0:
                a0=rng.randint(0,2*L);rays[1]['offset']=[s+(u-v)*a0+L*rng.randint(-2,2) for u,v,s in zip(rays[0]['slope'],rays[1]['slope'],rays[0]['offset'])]
            ps=[]
            for j in range(rng.randint(0,5)):
                terms=[]
                for i in range(rng.randint(0,6)):
                    es=[0]*d
                    for z in range(rng.randint(0,12)):es[rng.randrange(d)]+=1
                    terms.append([rng.randint(-8,8),es])
                if j%4==0:terms+= [[-v,es] for v,es in terms[:]]
                ps.append(terms)
            q={'variables':d,'rays':rays,'moduli':mods,'polynomials':ps};r=S.solve(q);ok,info=R.asymptotic_reference(q,r,2000000);c['cases']+=1;c[r['status']]+=1
            if not ok or not S.verify(q,r):bad(q)
            if _%250==0:print('progress',_,flush=True)
    elif a.suite=='concepts':
        for ix in range(600):
            k=rng.randint(2,7);d=rng.randint(1,3);kind=['divisibility','affine','modular'][ix%3]
            if kind=='divisibility':q={'variables':d,'atoms':[[rng.randrange(4) for _ in range(d)]+[rng.randint(1,5)] for _ in range(k)]};r=B.solve(q);local,ps,info=R.monomial_arrangement(q,1000000)
            elif kind=='affine':q={'variables':d,'forms':[[rng.randint(-3,3) for _ in range(d+1)] for _ in range(k)]};r=A.solve(q);ps=set(R.complete_affine_minima(kind,q,2000000)[0])
            else:
                q={'variables':d,'atoms':[{'modulus':rng.choice([2,3,4,6]),'residue':0,'terms':[[rng.randint(-3,3),[int(j==i) for j in range(d)]] for i in range(d)]} for _ in range(k)]};r=M.solve(q);ps=set(R.polynomial_full(q)[0])
            if r['status']!='COMPLETE':c['unknown_native']+=1;continue
            z=C.basis(kind,q,r);ok,info=R.basis_reference(k,ps,z,5000000);c['bases']+=1;c['prime_clauses']+=info['prime_clauses']
            if not ok or not C.verify_basis(kind,q,r,z):bad({'kind':kind,'request':q,'basis':z})
            for target in range(k):
                features=[i for i in range(k) if i!=target and rng.randrange(3)!=0];z=C.synthesize(kind,q,r,target,features);ok,info=R.concept_reference(ps,target,features,z,5000000);c['concepts']+=1;c[z['status']]+=1
                if not ok or not C.verify_concept(kind,q,r,z):bad({'kind':kind,'request':q,'concept':z})
            if ix%100==0:print('progress',ix,flush=True)
    elif a.suite=='prime':
        for i in range(300):
            n=int(nextprime(rng.randrange(2**(16+i%24),2**(17+i%24))));cert=P.prove(n,seconds=1);c['attempts']+=1
            if cert is None:c['unknown']+=1;continue
            w=R.Work(100000);ok=R.lucas_order(n,cert,w);c['certificates']+=1
            if not ok or not isprime(n) or not P.verify(n,cert):bad({'n':n})
            if n>2:
                import copy
                z=copy.deepcopy(cert);z['nodes'][str(n)]['witness']=1;c['negative_controls']+=1
                if R.lucas_order(n,z,R.Work(100000)) or P.verify(n,z):bad({'tampered':n})
            if i%50==0:print('progress',i,flush=True)
    else:raise ValueError(a.suite)
    out={'suite':a.suite,'seed':29204,'counts':dict(c),'failures':fail,'elapsed_seconds':round(time.monotonic()-t,3)};a.output.write_text(json.dumps(out,indent=2));print(out,flush=True);return bool(fail)
if __name__=='__main__':raise SystemExit(main())
