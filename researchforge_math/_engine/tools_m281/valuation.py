"""Parametric monomial divisibility over EVERY positive modulus m >= 2.
Reduction to homogeneous nonnegative prime-valuation inequalities. Exact dual
certificates or scaled rational counterexamples; no fixed modulus enumeration.
"""
from math import gcd,lcm
from fractions import Fraction
from tools_m277 import cuts
from tools_m225.common import digest

SCHEMA='rf.m281.valuation.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'variables','premises','goal'}:raise ValueError('request fields')
    d=q['variables'];ps=q['premises'];g=q['goal']
    if type(d) is not int or not 1<=d<=10 or type(ps) is not list or len(ps)>32:raise ValueError('dimensions')
    for r in [*ps,g]:
        if type(r) is not list or len(r)!=d+1 or any(type(v) is not int or not 0<=v<=10000 for v in r) or r[-1]==0:raise ValueError('monomial row: exponents then positive modulus exponent')
    # variables (v_p(x_1),...,v_p(x_d),v_p(m)); normalized strict violation
    rows=[[*[int(i==j) for j in range(d+1)],int(i==d)] for i in range(d+1)]
    rows += [r[:-1]+[-r[-1],0] for r in ps]
    rows += [[-x for x in g[:-1]]+[g[-1],1]]
    return d,rows

def verify(q,r):
    try:
        d,rows=parse(q)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q):return False
        vac=any(not any(p[:-1]) for p in q['premises'])
        if r['status']=='PROVED_VACUOUS_DIVISIBILITY':return vac
        if vac:return False
        if r['status']=='PROVED_ALL_MODULI':
            w=r['weights']
            if type(w) is not list or len(w)!=len(rows) or any(type(v) is not int or v<0 or v.bit_length()>4096 for v in w):return False
            return all(sum(wi*row[j] for wi,row in zip(w,rows))==0 for j in range(d+1)) and sum(wi*row[-1] for wi,row in zip(w,rows))>0
        if r['status']=='REFUTED_UNIVERSAL_DIVISIBILITY':
            v=r['valuation'];return type(v) is list and len(v)==d+1 and all(type(x) is int and 0<=x and x.bit_length()<=4096 for x in v) and all(cuts.holds(row,v) for row in rows)
        return False
    except (TypeError,ValueError,KeyError,IndexError,OverflowError):return False

def solve(q,seconds=3,pivots=512):
    d,rows=parse(q);meta={'schema':SCHEMA,'request_sha256':digest(q)}
    if any(not any(p[:-1]) for p in q['premises']):return {**meta,'status':'PROVED_VACUOUS_DIVISIBILITY'}
    status,v=cuts.relaxation(d+1,rows,seconds,pivots)
    if status=='INFEASIBLE':
        w=[0]*len(rows)
        for i,weight in v:w[i]=weight
        out={**meta,'status':'PROVED_ALL_MODULI','weights':w}
    elif status=='FEASIBLE':
        den=lcm(*(a.denominator for a in v));vs=[int(a*den) for a in v]
        g=gcd(*vs);vs=[x//g for x in vs] if g>1 else vs
        out={**meta,'status':'REFUTED_UNIVERSAL_DIVISIBILITY','valuation':vs}
        # Compact symbolic witness m=2^t, xi=2^vi; never allocate giant ints.
    else:return {**meta,'status':'UNKNOWN_BUDGET'}
    return out if verify(q,out) else {**meta,'status':'UNKNOWN_CERTIFICATE'}

def reduce(q,cap=32):
    r=solve(q)
    if r['status']!='PROVED_ALL_MODULI':return {'status':'NOT_PROVED','result':r}
    ps=q['premises'][:];i=0;tests=0;unknown=0
    while i<len(ps) and tests<cap:
        trial={**q,'premises':ps[:i]+ps[i+1:]};s=solve(trial);tests+=1
        if s['status']=='PROVED_ALL_MODULI':ps=trial['premises'];r=s
        else:
            unknown+=s['status']!='REFUTED_UNIVERSAL_DIVISIBILITY';i+=1
    return {'status':'DELETION_MINIMAL' if i==len(ps) and unknown==0 else 'REDUCED_ONLY','request':{**q,'premises':ps},'result':r,'tests':tests}

# A joint primal/dual feasibility problem synthesizes a sharp universal exponent.
# A u >= b, u >= 0, A^T lambda <= c, lambda >= 0, c.u = b.lambda.
# Weak duality + equality is an independently replayable optimality certificate.
OPT_SCHEMA='rf.m281.sharp_valuation.v1'
def opt_parse(q):
    if type(q) is not dict or set(q)!={'variables','premises','product'}:raise ValueError('opt fields')
    d=q['variables'];ps=q['premises'];c=q['product'];parse({'variables':d,'premises':ps,'goal':c+[1]})
    return d,ps,c

def wire(x):return [x.numerator,x.denominator]
def unwire(x):
    if type(x) is not list or len(x)!=2 or any(type(i) is not int or i.bit_length()>4096 for i in x) or x[1]<=0 or gcd(*x)!=1:raise ValueError('invalid rational')
    return Fraction(*x)

def opt_verify(q,r):
    try:
        d,ps,c=opt_parse(q)
        if r['schema']!=OPT_SCHEMA or r['request_sha256']!=digest(q):return False
        vac=any(not any(p[:-1]) for p in ps)
        if r['status']=='VACUOUS_PREMISES':return vac
        if r['status']!='SHARP' or vac:return False
        u=list(map(unwire,r['primal']));w=list(map(unwire,r['dual']));v=unwire(r['optimal_rational'])
        if len(u)!=d or len(w)!=len(ps) or any(x<0 for x in u+w):return False
        if any(sum(a*x for a,x in zip(p[:-1],u))<p[-1] for p in ps):return False
        if any(sum(p[j]*x for p,x in zip(ps,w))>c[j] for j in range(d)):return False
        if v!=sum(a*x for a,x in zip(c,u)) or v!=sum(p[-1]*x for p,x in zip(ps,w)):return False
        if type(r['integer_exponent']) is not int or r['integer_exponent']!=v.numerator//v.denominator:return False
        s=r['sharpness_valuation']
        if type(s) is not list or len(s)!=d+1 or any(type(x) is not int or x<0 or x.bit_length()>4096 for x in s) or s[-1]<1:return False
        return all(sum(a*x for a,x in zip(p[:-1],s))>=p[-1]*s[-1] for p in ps) and sum(a*x for a,x in zip(c,s))==v*s[-1]
    except (TypeError,ValueError,KeyError,IndexError,OverflowError):return False

def optimize(q,seconds=3,pivots=1024):
    from tools_m276 import linear
    d,ps,c=opt_parse(q);n=len(ps);meta={'schema':OPT_SCHEMA,'request_sha256':digest(q)}
    if any(not any(p[:-1]) for p in ps):return {**meta,'status':'VACUOUS_PREMISES'}
    cols=[]
    # Variables [u (d), primal slack (n), dual weights (n), dual slack (d)]
    for j in range(d):cols.append({**{i:p[j] for i,p in enumerate(ps) if p[j]},**({n+d:c[j]} if c[j] else {})})
    cols.extend({i:-1} for i in range(n))
    for p in ps:cols.append({**{n+j:p[j] for j in range(d) if p[j]},n+d:-p[-1]})
    cols.extend({n+j:1} for j in range(d))
    status,v,_=linear.feasible(cols,[p[-1] for p in ps]+c+[0],pivots,seconds)
    if status!='FEASIBLE':return {**meta,'status':'UNKNOWN_BUDGET'}
    u=v[:d];w=v[d+n:d+2*n];value=sum((a*x for a,x in zip(c,u)),Fraction(0));den=lcm(*(x.denominator for x in u),1)
    out={**meta,'status':'SHARP','primal':list(map(wire,u)),'dual':list(map(wire,w)), 'optimal_rational':wire(value),'integer_exponent':value.numerator//value.denominator,'sharpness_valuation':[int(x*den) for x in u]+[den]}
    return out if opt_verify(q,out) else {**meta,'status':'UNKNOWN_CERTIFICATE'}
