"""Exact convex-hull refutation of polynomial threshold classes; affine-line
alternation certifies degree lower bounds. Finite separators are not theorems."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb,gcd,lcm,prod
from tools_m276 import linear
from tools_m225.common import digest
from .valuation import wire,unwire
SCHEMA='rf.m281.threshold.v1'
def parse(q):
    if type(q) is not dict or set(q)!={'rows','degree'}:raise ValueError('fields')
    rows=q['rows'];d=q['degree']
    if type(rows) is not list or not 2<=len(rows)<=1024 or type(d) is not int or not 1<=d<=10:raise ValueError('bounds')
    if type(rows[0]) is not list or not 2<=len(rows[0])<=13:raise ValueError('row')
    k=len(rows[0])-1
    if comb(k+d,d)>125:raise ValueError('monomial budget')
    if any(type(r) is not list or len(r)!=k+1 or any(type(x) is not int or x.bit_length()>128 for x in r) or r[-1] not in (0,1) for r in rows):raise ValueError('rows')
    if {r[-1] for r in rows}!={0,1}:raise ValueError('both classes required')
    return rows,[s for j in range(1,d+1) for s in combinations_with_replacement(range(k),j)]

def lift(r,basis):return [prod(r[i] for i in m) for m in basis]

def verify(q,r):
    try:
        rows,basis=parse(q);D=len(basis)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q):return False
        if r['status']=='REFUTED_POLYNOMIAL_THRESHOLD_CLASS':
            acc=[Fraction(0)]*D;sums=[Fraction(0),Fraction(0)];seen=set()
            for ix,w in r['weights']:
                if type(ix) is not int or not 0<=ix<len(rows) or ix in seen:return False
                seen.add(ix);v=unwire(w)
                if v<=0:return False
                row=rows[ix];y=row[-1];sums[y]+=v
                for j,x in enumerate(lift(row,basis)):acc[j]+=v*x*(1 if y else -1)
            return sums==[1,1] and not any(acc)
        if r['status']=='FINITE_SEPARATOR':
            co=r['coefficients'];b=r['bias']
            if type(co) is not list or len(co)!=D or any(type(v) is not int or v.bit_length()>4096 for v in [*co,b]):return False
            return all((1 if row[-1] else -1)*(sum(a*x for a,x in zip(co,lift(row,basis)))+b)>0 for row in rows)
        return False
    except (ValueError,TypeError,IndexError,KeyError,OverflowError):return False

def solve(q,seconds=8,pivots=2048):
    rows,basis=parse(q);D=len(basis);meta={'schema':SCHEMA,'request_sha256':digest(q)};cols=[]
    for row in rows:
        y=row[-1];sgn=1 if y else -1
        cols.append({**{j:sgn*x for j,x in enumerate(lift(row,basis)) if x},D+(0 if y else 1):1})
    status,v,_=linear.feasible(cols,[0]*D+[1,1],pivots,seconds)
    if status=='FEASIBLE':out={**meta,'status':'REFUTED_POLYNOMIAL_THRESHOLD_CLASS','weights':[[i,wire(x)] for i,x in enumerate(v) if x]}
    elif status=='INFEASIBLE':
        co=[-x for x in v[:D]]+[(v[D+1]-v[D])/2];den=lcm(*(x.denominator for x in co),1);ci=[int(x*den) for x in co];g=gcd(*ci);ci=[x//g for x in ci] if g else ci
        out={**meta,'status':'FINITE_SEPARATOR','coefficients':ci[:-1],'bias':ci[-1]}
    else:return {**meta,'status':'UNKNOWN_BUDGET'}
    return out if verify(q,out) else {**meta,'status':'UNKNOWN_CERTIFICATE'}

LINE_SCHEMA='rf.m281.affine_alternation.v1'
def line_parse(q):
    if type(q) is not dict or set(q)!={'origin','direction','records'}:raise ValueError('line fields')
    a=q['origin'];v=q['direction'];rs=q['records']
    if type(a) is not list or not 1<=len(a)<=32 or type(v) is not list or len(v)!=len(a) or not any(v) or any(type(x) is not int or x.bit_length()>4096 for x in a+v):raise ValueError('line')
    if type(rs) is not list or not 1<=len(rs)<=100000:raise ValueError('records')
    last=None
    for r in rs:
        if type(r) is not list or len(r)!=2 or any(type(x) is not int or x.bit_length()>4096 for x in r) or r[1] not in (0,1) or (last is not None and r[0]<=last):raise ValueError('sorted distinct integer parameters and labels required')
        last=r[0]
    return a,v,rs

def line_solve(q):
    a,v,rs=line_parse(q);seq=[rs[0]]
    for r in rs[1:]:
        if seq[-1][1]!=r[1]:seq.append(r)
    return {'schema':LINE_SCHEMA,'request_sha256':digest(q),'status':'DEGREE_LOWER_BOUND','minimum_degree':len(seq)-1,'alternating_subsequence':seq}

def line_verify(q,r):
    try:
        a,v,rs=line_parse(q);seq=r['alternating_subsequence'];labels=dict(rs)
        return r['schema']==LINE_SCHEMA and r['request_sha256']==digest(q) and r['status']=='DEGREE_LOWER_BOUND' and type(r['minimum_degree']) is int and r['minimum_degree']==len(seq)-1 and len(seq)>=1 and all(type(t) is int and type(y) is int and labels.get(t)==y for t,y in seq) and all(t<u and y!=z for (t,y),(u,z) in zip(seq,seq[1:]))
    except (ValueError,TypeError,KeyError,IndexError):return False
