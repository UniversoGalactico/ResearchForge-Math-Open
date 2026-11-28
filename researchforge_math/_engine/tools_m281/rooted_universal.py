"""Universal no-go families derived from GTRE M27 AG07 T6 (not GTC).
T6 is a pre-existing proved classification; this module implements its closed
form and constructs exact parametric counterexamples for fixed residue banks.
"""
from math import gcd,lcm,isqrt
from tools_m225.common import digest
from . import rooted

SCHEMA='rf.m281.rooted_bank.v1'

def divisors(m):
    lo=[];hi=[]
    for d in range(1,isqrt(m)+1):
        if m%d==0:
            lo.append(d)
            if d*d!=m:hi.append(m//d)
    return lo+hi[::-1]

def oriented(m,k,ds=None):
    return any(d<=m//2 and 0<=k-(m//d-2)<=d-1 and (d%2==0 or (k-(m//d-2))%2==0) for d in (divisors(m) if ds is None else ds))

def decide(a,b,ds=None):
    if type(a) is not int or type(b) is not int or min(a,b)<1:raise ValueError('positive leaf counts')
    m=a+b+2;ds=divisors(m) if ds is None else ds
    return oriented(m,a,ds) or oriented(m,b,ds)

def prime(p):
    if type(p) is not int or p<2:return False
    if p%2==0:return p==2
    return all(p%d for d in range(3,isqrt(p)+1,2))

def invariants(a,b,moduli):
    m=a+b+2;gap=b-a
    return {'m':m,'gcd_ab':gcd(a,b),'gcd_am':gcd(a,m),'gcd_bm':gcd(b,m),'gcd_gap_m':gcd(gap,m),
            'v2_a':(a&-a).bit_length()-1,'v2_b':(b&-b).bit_length()-1,'v2_m':(m&-m).bit_length()-1,
            'prime_m':False, # only called for m=6*p, p prime >3
            'residues':[[a%k,b%k,m%k,gap%k] for k in moduli]}

def parse(q):
    if type(q) is not dict or set(q)!={'moduli'}:raise ValueError('moduli field')
    mods=q['moduli']
    if type(mods) is not list or len(mods)>32 or any(type(k) is not int or not 2<=k<=1000000 for k in mods):raise ValueError('moduli')
    L=lcm(6,*mods);N=lcm(7,3*L-7,3)
    return mods,L,N

def solve(q,max_candidates=5000,max_prime=10**10):
    mods,L,N=parse(q);meta={'schema':SCHEMA,'request_sha256':digest(q)}
    if type(max_candidates) is not int or not 1<=max_candidates<=100000 or type(max_prime) is not int or not 5<=max_prime<=10**12:raise ValueError('search cap')
    # Every p=1 mod N with p>L+10 is a valid constructive witness.
    start=max(1,(L+10)//N+1)
    for k in range(start,start+max_candidates):
        p=1+k*N
        if p>max_prime:break
        if not prime(p):continue
        m=6*p;a=2*p-3;b=4*p+1;u=a+L;v=b-L;ds=sorted([1,2,3,6,p,2*p,3*p,6*p]);sig=invariants(a,b,mods)
        r={**meta,'status':'REFUTED_FIXED_RESIDUE_BANK','L':L,'progression':N,'prime':p,'m':m,'good':[a,b],'bad':[u,v],
            'divisors':ds,'shared_invariants':sig,'attempts':k-start+1}
        if not verify(q,r):raise ArithmeticError('constructed collision did not verify')
        return r
    return {**meta,'status':'UNKNOWN_CONCRETE_WITNESS_BUDGET','L':L,'progression':N}

def verify(q,r):
    try:
        mods,L,N=parse(q);p=r['prime']
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status']!='REFUTED_FIXED_RESIDUE_BANK' or type(p) is not int or not L+10<p<=10**12 or p%N!=1 or not prime(p):return False
        m=6*p;a=2*p-3;b=4*p+1;u=a+L;v=b-L;ds=sorted([1,2,3,6,p,2*p,3*p,6*p])
        if r['L']!=L or r['progression']!=N or r['m']!=m or r['good']!=[a,b] or r['bad']!=[u,v] or r['divisors']!=ds or not (0<a<=b and 0<u<=v):return False
        sig=invariants(a,b,mods)
        return sig==r['shared_invariants']==invariants(u,v,mods) and decide(a,b,ds) and not decide(u,v,ds)
    except (ValueError,TypeError,IndexError,KeyError,OverflowError):return False

def prime_slice(p):
    """Finite symbolic degree bound from the four divisors of 2*p.
    The family is unbounded by infinitude of primes, proved in README_M281.
    """
    if type(p) is not int or not 5<=p<=10**12 or not prime(p):raise ValueError('odd prime >=5')
    return {'prime':p,'m':2*p,'divisors':[1,2,p,2*p], 'alternating_interval':[1,p-3], 'polynomial_threshold_degree_lower_bound':p-4,
            'semialgebraic_total_degree_lower_bound':(p-4+1)//2}
