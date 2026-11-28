"""Stronger fixed-vocabulary obstruction using finite polynomial p-adic valuations.
Uses GTRE T6 and Dirichlet's theorem on primes in arithmetic progressions.
The concrete certificate needs neither Dirichlet nor a probabilistic prime test.
See README_M281.md for the universal construction and exact scope.
"""
from math import gcd,lcm,comb
from time import monotonic
from tools_m225.common import digest
from . import hybrid as H,rooted_universal as U,primecert as P
SCHEMA='rf.m281.hybrid_padic.v1'

def parse(request):
    if type(request) is not dict or set(request)!={'moduli','polynomials','valuations'}:raise ValueError('fields')
    mods,signs=H.parse({k:request[k] for k in ('moduli','polynomials')});raw=request['valuations'];vals=[]
    if type(raw) is not list or len(raw)>32:raise ValueError('valuation count')
    for item in raw:
        if type(item) is not dict or set(item)!={'prime','polynomial'}:raise ValueError('valuation fields')
        r=item['prime']
        if type(r) is not int or not 2<=r<=1000000 or not U.prime(r):raise ValueError('valuation prime')
        _,ps=H.parse({'moduli':[],'polynomials':[item['polynomial']]});vals.append((r,ps[0]))
    return mods,signs,vals

def vp(n,p):
    if not n:return None # infinite valuation
    n=abs(n);i=0
    while n%p==0:n//=p;i+=1
    return i

def shift_one(cs):
    """Coefficients of f(1+t), not numerical differentiation."""
    return [sum(c*comb(i,j) for i,c in enumerate(cs) if i>=j) for j in range(len(cs))]

def merge(congruences):
    a,m=0,1
    for b,n in congruences:
        g=gcd(m,n)
        if (b-a)%g:raise ArithmeticError('incompatible progression')
        q=n//g;a+=m*((b-a)//g*pow(m//g,-1,q)%q) if q>1 else 0;m*=q;a%=m
    return a,m

def constants(q,mods,signs,vals):
    C=q*(q-5)+2;L0=lcm(4,q,q-2,*mods);base=lcm(4,q,C,*mods);by_prime={}
    for r,f in vals:
        if not f:continue
        shifted=shift_one(H.substitute(f,q));s=next(i for i,v in enumerate(shifted) if v);v=vp(shifted[s],r)
        by_prime.setdefault(r,[]).append((s,v))
    params={}
    for r,items in sorted(by_prime.items()):
        # N's r-part cannot increase when L is divisible by r^H > r^v_r(C).
        # Choose E to preserve the initial unit, H to preserve every exact value.
        E=max(1,vp(base,r),*(v+1 for _,v in items))
        K=max(E+1,vp(C,r)+1,*(s*E+v+1 for s,v in items))
        params[r]=(E,K)
    L=lcm(L0,*(r**K for r,(E,K) in params.items()));N=lcm(4,q,C,C+q*L,*mods)
    A,M=merge([(1,N),*((1+r**E,r**(E+1)) for r,(E,K) in params.items())])
    if gcd(A,M)!=1:raise ArithmeticError('nonprimitive progression')
    bound=max(2*q+2*L+10,*(H.threshold(H.substitute(f,q,s)) for f in [*signs,*(f for _,f in vals)] for s in (0,L)),1)
    return L,A,M,bound,params

def observe(a,b,mods,signs,vals):
    return {'base':H.invariants(a,b,mods),'signs':[H.sign(H.evaluate(f,a,b)) for f in signs],'valuations':[vp(H.evaluate(f,a,b),r) for r,f in vals]}

def solve(request,seconds=20,max_candidates=10000,max_bits=256):
    mods,signs,vals=parse(request);meta={'schema':SCHEMA,'request_sha256':digest(request)}
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(max_candidates) is not int or not 1<=max_candidates<=100000 or type(max_bits) is not int or not 8<=max_bits<=256:raise ValueError('budget')
    polys=[*signs,*(f for _,f in vals)];q=next((q for q in range(7,10001,2) if U.prime(q) and all(not f or H.leading(f,q)!=0 for f in polys)),None)
    if q is None:return {**meta,'status':'UNKNOWN_Q_BUDGET'}
    L,A,M,bound,params=constants(q,mods,signs,vals)
    meta.update({'q':q,'L':L,'residue':A,'period':M,'bound':bound,'valuation_exponents':[[r,E,K] for r,(E,K) in params.items()]})
    start=max(0,(bound-A)//M+1);deadline=monotonic()+seconds
    for k in range(start,start+max_candidates):
        p=A+k*M;left=deadline-monotonic()
        if left<=0 or p.bit_length()>max_bits:break
        if not P.probable(p):continue
        cert=P.prove(p,min(left,5))
        if cert is None:continue
        a=p+q-5;b=(q-1)*p-q+3;u=a+L;v=b-L;m=q*p;ds=[1,q,p,m]
        out={**meta,'status':'REFUTED_HYBRID_PADIC_BANK','p':p,'p_certificate':cert,'m':m,'divisors':ds,'good':[a,b],'bad':[u,v],'observations':observe(a,b,mods,signs,vals),'attempts':k-start+1}
        if not verify(request,out):raise ArithmeticError('hybrid p-adic witness mismatch')
        return out
    return {**meta,'status':'UNKNOWN_CONCRETE_WITNESS_BUDGET'}

def verify(request,out):
    try:
        mods,signs,vals=parse(request);q=out['q'];p=out['p'];polys=[*signs,*(f for _,f in vals)]
        if out['schema']!=SCHEMA or out['request_sha256']!=digest(request) or out['status']!='REFUTED_HYBRID_PADIC_BANK' or type(q) is not int or not 7<=q<=10000 or not U.prime(q) or not P.verify(p,out['p_certificate']) or not all(not f or H.leading(f,q)!=0 for f in polys):return False
        L,A,M,bound,params=constants(q,mods,signs,vals)
        if (out['L'],out['residue'],out['period'],out['bound'])!=(L,A,M,bound) or out['valuation_exponents']!=[[r,E,K] for r,(E,K) in params.items()] or p<=bound or p%M!=A:return False
        a=p+q-5;b=(q-1)*p-q+3;u=a+L;v=b-L;m=p*q;ds=[1,q,p,m]
        if out['good']!=[a,b] or out['bad']!=[u,v] or out['m']!=m or out['divisors']!=ds or not (0<a<=b and 0<u<=v):return False
        return observe(a,b,mods,signs,vals)==observe(u,v,mods,signs,vals)==out['observations'] and U.decide(a,b,ds) and not U.decide(u,v,ds)
    except (TypeError,ValueError,IndexError,KeyError,OverflowError,RecursionError,ArithmeticError):return False
