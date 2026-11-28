"""Construct counterexamples to fixed hybrid banks of real polynomial sign
comparisons, residues, and selected gcd/valuation invariants on D(a,b).
Proof uses GTRE M27 AG07 T6 and primes in the class 1 mod N.
"""
from math import gcd,lcm,comb
from time import monotonic
from tools_m225.common import digest
from . import rooted_universal as U,primecert as P
SCHEMA='rf.m281.hybrid_bank.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'moduli','polynomials'}:raise ValueError('fields')
    mods,_,_=U.parse({'moduli':q['moduli']});raw=q['polynomials'];ps=[]
    if type(raw) is not list or len(raw)>32:raise ValueError('polynomial count')
    for poly in raw:
        if type(poly) is not list or len(poly)>128:raise ValueError('terms')
        terms={}
        for c,i,j in poly:
            if type(c) is not int or c.bit_length()>64 or type(i) is not int or type(j) is not int or min(i,j)<0 or i+j>12:raise ValueError('coefficient/exponents')
            terms[i,j]=terms.get((i,j),0)+c
        ps.append([(c,i,j) for (i,j),c in sorted(terms.items()) if c])
    return mods,ps

def sign(x):return (x>0)-(x<0)
def evaluate(poly,a,b):return sum(c*a**i*b**j for c,i,j in poly)
def leading(poly,q):
    d=max((i+j for c,i,j in poly),default=0)
    return sum(c*(q-1)**j for c,i,j in poly if i+j==d)
def substitute(poly,q,L=0):
    # a=p+q-5+L, b=(q-1)*p-q+3-L
    a=q-5+L;b=-q+3-L;out=[0]*13
    for c,i,j in poly:
        for k in range(i+1):
            for h in range(j+1):out[k+h]+=c*comb(i,k)*a**(i-k)*comb(j,h)*(q-1)**h*b**(j-h)
    while out and not out[-1]:out.pop()
    return out

def threshold(poly):
    if len(poly)<=1:return 1
    return 1+sum(abs(c) for c in poly[:-1])//abs(poly[-1])

def constants(q,mods,ps):
    L=lcm(4,q,q-2,*mods);C=q*(q-5)+2;C2=C+q*L;N=lcm(4,q,C,C2,*mods)
    bound=max(2*q+2*L+10,*(threshold(substitute(f,q,s)) for f in ps for s in (0,L)),1)
    return L,N,bound

def invariants(a,b,mods):
    m=a+b+2;gap=b-a
    return {'m':m,'gcd_ab':gcd(a,b),'gcd_am':gcd(a,m),'gcd_bm':gcd(b,m),'gcd_gap_m':gcd(gap,m),
            'v2_a':(a&-a).bit_length()-1,'v2_b':(b&-b).bit_length()-1,'v2_m':(m&-m).bit_length()-1,
            'prime_m':False,'residues':[[a%k,b%k,m%k,gap%k] for k in mods]}

def solve(request,seconds=20,max_candidates=10000,max_bits=192):
    mods,ps=parse(request);meta={'schema':SCHEMA,'request_sha256':digest(request)}
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(max_candidates) is not int or not 1<=max_candidates<=100000 or type(max_bits) is not int or not 8<=max_bits<=256:raise ValueError('budget')
    q=next((q for q in range(7,10001,2) if U.prime(q) and all(not f or leading(f,q)!=0 for f in ps)),None)
    if q is None:return {**meta,'status':'UNKNOWN_Q_BUDGET'}
    L,N,bound=constants(q,mods,ps);start=max(1,(bound-1)//N+1);deadline=monotonic()+seconds
    for k in range(start,start+max_candidates):
        p=1+k*N;left=deadline-monotonic()
        if left<=0 or p.bit_length()>max_bits:break
        if not P.probable(p):continue
        cert=P.prove(p,seconds=min(left,5))
        if cert is None:continue
        a=p+q-5;b=(q-1)*p-q+3;u=a+L;v=b-L;m=p*q;ds=[1,q,p,m]
        r={**meta,'status':'REFUTED_HYBRID_BANK','q':q,'p':p,'p_certificate':cert,'L':L,'progression':N,'bound':bound,'m':m,
            'good':[a,b],'bad':[u,v],'divisors':ds,'shared_invariants':invariants(a,b,mods),'signs':[sign(evaluate(f,a,b)) for f in ps], 'attempts':k-start+1}
        if not verify(request,r):raise ArithmeticError('hybrid witness mismatch')
        return r
    return {**meta,'status':'UNKNOWN_CONCRETE_WITNESS_BUDGET','q':q,'L':L,'progression':N,'bound':bound}

def verify(request,r):
    try:
        mods,ps=parse(request);q=r['q'];p=r['p']
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(request) or r['status']!='REFUTED_HYBRID_BANK' or type(q) is not int or not 7<=q<=10000 or not U.prime(q) or not P.verify(p,r['p_certificate']) or not all(not f or leading(f,q)!=0 for f in ps):return False
        L,N,bound=constants(q,mods,ps)
        if p<=bound or p%N!=1 or r['L']!=L or r['progression']!=N or r['bound']!=bound:return False
        a=p+q-5;b=(q-1)*p-q+3;u=a+L;v=b-L;m=p*q;ds=[1,q,p,m]
        if r['good']!=[a,b] or r['bad']!=[u,v] or r['m']!=m or r['divisors']!=ds or not (0<a<=b and 0<u<=v):return False
        return invariants(a,b,mods)==invariants(u,v,mods)==r['shared_invariants'] and [sign(evaluate(f,a,b)) for f in ps]==[sign(evaluate(f,u,v)) for f in ps]==r['signs'] and U.decide(a,b,ds) and not U.decide(u,v,ds)
    except (ValueError,TypeError,IndexError,KeyError,OverflowError,RecursionError):return False
