"""Infinite observational collisions along integer affine rays.
Exact polynomial substitution, eventual sign bounds and generalized CRT.
The engine certifies equality of observations, not an undeclared target property.
"""
from math import comb,gcd,lcm,prod
from tools_m225.common import digest
SCHEMA='rf.m281.affine_asymptotic.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'variables','rays','polynomials','moduli'}:raise ValueError('fields')
    d=q['variables'];rays=q['rays'];raw=q['polynomials'];mods=q['moduli']
    if type(d) is not int or not 1<=d<=12 or type(rays) is not list or len(rays)!=2:raise ValueError('dimensions')
    for r in rays:
        if type(r) is not dict or set(r)!={'slope','offset'}:raise ValueError('ray')
        for x in (r['slope'],r['offset']):
            if type(x) is not list or len(x)!=d or any(type(v) is not int or v.bit_length()>128 for v in x):raise ValueError('coordinates')
    if type(raw) is not list or len(raw)>64 or type(mods) is not list or len(mods)>64 or any(type(m) is not int or not 2<=m or m.bit_length()>64 for m in mods):raise ValueError('bank')
    ps=[]
    for p in raw:
        if type(p) is not list or len(p)>128:raise ValueError('terms')
        terms={}
        for c,e in p:
            if type(c) is not int or c.bit_length()>128 or type(e) is not list or len(e)!=d or any(type(v) is not int or v<0 for v in e) or sum(e)>16:raise ValueError('monomial')
            e=tuple(e);terms[e]=terms.get(e,0)+c
        ps.append([(c,e) for e,c in sorted(terms.items()) if c])
    return d,rays,ps,mods

def sign(x):return (x>0)-(x<0)
def point(r,t):return [a*t+b for a,b in zip(r['slope'],r['offset'])]
def value(poly,x):return sum(c*prod(v**k for v,k in zip(x,e) if k) for c,e in poly)
def degree(poly):return max((sum(e) for c,e in poly),default=0)
def convolution(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):out[i+j]+=x*y
    return out

def expand(poly,ray):
    out=[0]*(degree(poly)+1)
    for c,e in poly:
        term=[c]
        for a,b,k in zip(ray['slope'],ray['offset'],e):
            if k:term=convolution(term,[comb(k,i)*a**i*b**(k-i) for i in range(k+1)])
        for i,x in enumerate(term):out[i]+=x
    while len(out)>1 and not out[-1]:out.pop()
    return out

def polyval(cs,t):
    out=0
    for x in reversed(cs):out=out*t+x
    return out

def stabilize(cs):
    # For t>=T>=1: |lower terms| <= sum |ci|*t^(d-1) < |lead|*t^d.
    return {'coefficients':cs,'sign':sign(cs[-1]),'threshold':1 if len(cs)==1 else 1+sum(map(abs,cs[:-1]))//abs(cs[-1])}

def residue_conditions(rays,L):
    a,b=rays;constraints=[]
    for i,(u,v,s,t) in enumerate(zip(a['slope'],b['slope'],a['offset'],b['offset'])):
        A=u-v;C=t-s;g=gcd(A,L)
        if C%g:return None,{'kind':'coordinate','index':i}
        m=L//g;r=(C//g*pow(A//g,-1,m))%m if m>1 else 0
        constraints.append((m,r))
    for i,(m,a) in enumerate(constraints):
        for j,(n,b) in enumerate(constraints[:i]):
            if (a-b)%gcd(m,n):return None,{'kind':'incompatible_pair','indices':[j,i]}
    return constraints,None

def crt_merge(constraints):
    a=0;m=1
    for n,b in constraints:
        g=gcd(m,n);q=n//g
        a+=m*((b-a)//g*pow(m//g,-1,q)%q) if q>1 else 0;m*=q;a%=m
    return a,m

def solve(q):
    d,rays,ps,mods=parse(q);L=lcm(*mods,1);meta={'schema':SCHEMA,'request_sha256':digest(q),'modulus_lcm':L}
    c,bad=residue_conditions(rays,L)
    if bad:return {**meta,'status':'NO_MODULAR_COLLISION','obstruction':bad}
    a,m=crt_merge(c);zs=[[stabilize(expand(p,r)) for r in rays] for p in ps];T=max([1]+[z['threshold'] for x in zs for z in x]);first=T+(a-T)%m
    status='EVENTUAL_COLLISION_PROGRESSION' if all(x[0]['sign']==x[1]['sign'] for x in zs) else 'EVENTUAL_SIGN_DISTINCTION'
    out={**meta,'status':status,'period':m,'residue':a,'threshold':T,'first':first,'polynomial_certificates':zs}
    if not verify(q,out):raise ArithmeticError('asymptotic certificate failed')
    return out

def verify(q,r):
    """Independent substitution verification via D+1 evaluations (root bound).
    Congruence completeness checked by lcm of each coordinate's exact period.
    """
    try:
        d,rays,ps,mods=parse(q);L=lcm(*mods,1)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['modulus_lcm']!=L:return False
        status=r['status'];c,bad=residue_conditions(rays,L)
        if status=='NO_MODULAR_COLLISION':return bad is not None and r['obstruction']==bad
        if bad is not None or status not in ('EVENTUAL_COLLISION_PROGRESSION','EVENTUAL_SIGN_DISTINCTION'):return False
        m=r['period'];a=r['residue'];T=r['threshold'];first=r['first'];zs=r['polynomial_certificates']
        if any(type(x) is not int for x in (m,a,T,first)) or m!=lcm(*(p for p,_ in c),1) or not 0<=a<m or T<1 or first!=T+(a-T)%m or len(zs)!=len(ps):return False
        if any((u-v)*m%L or ((u-v)*a+s-t)%L for u,v,s,t in zip(rays[0]['slope'],rays[1]['slope'],rays[0]['offset'],rays[1]['offset'])):return False
        signs=[];thresholds=[]
        for p,pair in zip(ps,zs):
            if type(pair) is not list or len(pair)!=2:return False
            ss=[];D=degree(p)
            for ray,z in zip(rays,pair):
                cs=z['coefficients']
                if type(cs) is not list or not 1<=len(cs)<=D+1 or any(type(x) is not int or x.bit_length()>8192 for x in cs) or (len(cs)>1 and not cs[-1]):return False
                if any(polyval(cs,t)!=value(p,point(ray,t)) for t in range(D+1)):return False
                if z!=stabilize(cs):return False
                thresholds.append(z['threshold']);ss.append(z['sign'])
            signs.append(ss)
        if T!=max([1]+thresholds):return False
        return status==('EVENTUAL_COLLISION_PROGRESSION' if all(a==b for a,b in signs) else 'EVENTUAL_SIGN_DISTINCTION')
    except (TypeError,ValueError,KeyError,IndexError,OverflowError):return False
