"""Certified factorization and compact positive/negative oracle for GTRE T6.
The mathematical bridge from divisors to root-zero labelings is the existing
T6 cycle theorem, not a new proof of GTC. Positive witnesses encode cycles
and arithmetic progressions without materializing the tree's vertices.
"""
from math import prod
from tools_m225.common import digest
from . import primecert as P,rooted_universal as U,rooted as R
SCHEMA='rf.m281.rooted_factor.v1'

def parse(q):
    if type(q) is not dict or set(q) not in ({'a','b'},{'a','b','factorization'}):raise ValueError('fields')
    a,b=q['a'],q['b']
    if type(a) is not int or type(b) is not int or min(a,b)<1 or (a+b+2).bit_length()>256:raise ValueError('positive leaf counts; 256-bit modulus bound')
    return a,b,a+b+2

def divisors(m,fs,cap=1000000):
    if not P.verify_factorization(m,fs):raise ValueError('invalid factorization')
    if prod(a['exponent']+1 for a in fs)>cap:raise ValueError('divisor budget')
    ds=[1]
    for a in fs:
        p,e=a['prime'],a['exponent'];ds=[d*p**i for d in ds for i in range(e+1)]
    return sorted(ds)

def oriented(m,k,d):return 1<=d<=m//2 and m%d==0 and 0<=k-(m//d-2)<=d-1 and (d%2==0 or (k-(m//d-2))%2==0)

def compress(m,k,d):
    if not oriented(m,k,d):raise ValueError('invalid admissible divisor')
    x=m-d;j=k-(m//d-2);pairs=j//2;fixed=m-d//2 if j%2 else None
    return {'center':0,'hub_m':m,'hub_x':x,'second_leaf_count':k,'divisor':d,
            'mandatory_cycle':{'start':d,'step':d,'count':m//d-1},'pairs':pairs,'fixed_point':fixed,
            'paired_low':{'start':x+1,'count':pairs},'paired_high':{'start':m-pairs,'count':pairs}}

def verify_compact(m,k,w):
    try:
        d=w['divisor']
        if type(d) is not int or not oriented(m,k,d) or w!=compress(m,k,d):return False
        x=m-d;z=w['mandatory_cycle'];p=w['pairs'];f=w['fixed_point']
        if z['start']!=d or z['step']!=d or z['start']+(z['count']-1)*d!=x or 2*p+int(f is not None)>d-1:return False
        # High interval consists of reflection pairs y -> m+x-y, plus its
        # unique fixed point when d is even. The two selected blocks are
        # disjoint, and neither intersects the mandatory low cycle.
        if p and not (x+p<m-p):return False
        if f is not None and (d%2 or 2*f!=m+x or not x+p<f<m-p):return False
        return z['count']+2*p+int(f is not None)==k+1
    except (ValueError,TypeError,KeyError,IndexError):return False

def materialize(w,cap=2048):
    m=w['hub_m'];k=w['second_leaf_count']
    if m>cap or not verify_compact(m,k,w):raise ValueError('materialization limit')
    z=w['mandatory_cycle'];S={z['start']+i*z['step'] for i in range(z['count'])}
    for key in ('paired_low','paired_high'):
        a=w[key];S.update(range(a['start'],a['start']+a['count']))
    if w['fixed_point'] is not None:S.add(w['fixed_point'])
    x=w['hub_x'];return {'center':0,'hub_m':m,'hub_x':x,'leaves_x':sorted(S-{x}),'leaves_m':sorted(set(range(1,m))-S)}

def solve(q,seconds=20):
    a,b,m=parse(q);meta={'schema':SCHEMA,'request_sha256':digest(q),'m':m}
    fs=q.get('factorization')
    if fs is None:fs=P.factor_certified(m,seconds)
    if fs is None:return {**meta,'status':'UNKNOWN_FACTORIZATION_BUDGET'}
    try:ds=divisors(m,fs)
    except ValueError:return {**meta,'status':'UNKNOWN_OR_INVALID_FACTORIZATION'}
    for k in (a,b):
        d=next((d for d in ds if oriented(m,k,d)),None)
        if d is not None:
            w=compress(m,k,d);assert verify_compact(m,k,w)
            return {**meta,'status':'ROOT_ZERO_EXISTS','factorization':fs,'divisor_count':len(ds),'label':w}
    return {**meta,'status':'ROOT_ZERO_IMPOSSIBLE','factorization':fs,'divisor_count':len(ds)}

def verify(q,r):
    try:
        a,b,m=parse(q)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['m']!=m:return False
        fs=r['factorization'];ds=divisors(m,fs)
        if r['divisor_count']!=len(ds) or ('factorization' in q and q['factorization']!=fs):return False
        if r['status']=='ROOT_ZERO_EXISTS':
            w=r['label'];k=w['second_leaf_count'];return k in (a,b) and verify_compact(m,k,w)
        if r['status']=='ROOT_ZERO_IMPOSSIBLE':return not any(oriented(m,k,d) for k in (a,b) for d in ds)
        return False
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False
