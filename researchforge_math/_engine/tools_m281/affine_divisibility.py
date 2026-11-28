"""Exact extension of RF-M281 linear divisibility to affine integer forms.
A*x+c == 0 mod m. Apply Smith row operations to -c; count solvability via
individual congruences, then reuse exact polynomial-tail prime replacement.
The affine RHS introduces exceptional primes even in rationally inconsistent
subsystems. All claims remain literal arithmetic, not feature oracle claims.
"""
from math import gcd,prod
from random import Random
from tools_m225.common import digest
from . import linear_divisibility as L,boolean_divisibility as B,crt
SCHEMA='rf.m281.affine_divisibility.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'variables','forms'}:raise ValueError('fields')
    d=q['variables'];forms=q['forms']
    if type(d) is not int or not 1<=d<=5 or type(forms) is not list or not 1<=len(forms)<=10 or any(type(r) is not list or len(r)!=d+1 or any(type(x) is not int or abs(x)>64 for x in r) for r in forms):raise ValueError('affine bank dimensions/coefficients')
    return d,forms

def descriptor(rows,d,cert,transform=False):
    A=[r[:-1] for r in rows];b=[-r[-1] for r in rows];v=L.smith_verify(A,d,cert,transform)
    diag,V=v if transform else (v,None)
    for o in cert['ops']:
        typ,axis,i,*rest=o
        if axis=='c':continue
        if typ=='neg':b[i]=-b[i]
        elif typ=='swap':j=rest[0];b[i],b[j]=b[j],b[i]
        else:j,c=rest;b[i]+=c*b[j]
        if any(x.bit_length()>1024 for x in b):raise L.Limit('affine RHS budget')
    r=len(diag);desc=(diag,b[:r],gcd(*b[r:]))
    return (desc,V) if transform else desc

def subsets(q,certs=None):
    d,forms=parse(q);k=len(forms);out=[];ds=[]
    if certs is not None and (type(certs) is not list or len(certs)!=1<<k):raise ValueError('subset coverage')
    for s in range(1<<k):
        rows=[r for j,r in enumerate(forms) if s>>j&1];c=L.smith([r[:-1] for r in rows],d) if certs is None else certs[s];ds.append(descriptor(rows,d,c));out.append(c)
    return out,ds

def exceptional(ds):
    ex=L.exceptional([a for a,_,_ in ds])
    for z in {z for _,_,z in ds if z>1}:
        if z>10**9:raise L.Limit('zero-row gcd factorization budget')
        for p,q in crt.factor(z).items():
            e=0
            while q>1:e+=1;q//=p
            ex[p]=max(ex.get(p,0),e+1)
    return dict(sorted(ex.items()))

def polys(ds,d,k,p=None,t=None):
    rows=[];m=p**t if p is not None and t is not None else None
    for diag,b,z in ds:
        c=1
        if z and (m is None or z%m):c=0
        if c and p is not None:
            for s,h in zip(diag,b):
                if t is None:
                    g=1
                    while s%p==0:g*=p;s//=p
                else:g=gcd(s,m)
                if h%g:c=0;break
                c*=g
        v=[0]*(d+1);v[d-len(diag)]=c;rows.append(v)
    return L.mobius(rows,k)

def exact_counts(ds,d,k,m):
    values=[]
    for diag,b,z in ds:
        g=[gcd(m,a) for a in diag]
        n=m**(d-len(diag))*prod(g) if z%m==0 and all(h%v==0 for h,v in zip(b,g)) else 0
        values.append([n])
    out=[v[0] for v in L.mobius(values,k)]
    if any(v<0 for v in out) or sum(out)!=m**d:raise ArithmeticError('affine count inversion')
    return out

def solve(q,seconds=90,op_cap=15000000,prime_cap=4096,exponent_cap=256):
    d,forms=parse(q);k=len(forms);meta={'schema':SCHEMA,'request_sha256':digest(q),'limits':{'seconds':seconds,'op_cap':op_cap,'prime_cap':prime_cap,'exponent_cap':exponent_cap}}
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(op_cap) is not int or not 1<=op_cap<=10**8 or type(prime_cap) is not int or not 1<=prime_cap<=8192 or type(exponent_cap) is not int or not 1<=exponent_cap<=1024:raise ValueError('budget')
    try:
        cs,ds=subsets(q);ex=exceptional(ds);v=L.minima(ds,d,k,ex,op_cap=op_cap,prime_cap=prime_cap,exponent_cap=exponent_cap,seconds=seconds,polys_fn=polys)
        return {**meta,'status':'COMPLETE','smith':cs,'exceptional_primes':[[p,e] for p,e in ex.items()],**v,'patterns':[x['pattern'] for x in v['minima']]}
    except L.Limit as e:return {**meta,'status':'UNKNOWN_BUDGET','reason':str(e)}

def recover(q,r):
    d,forms=parse(q);k=len(forms)
    if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status']!='COMPLETE':raise ValueError('complete affine bank required')
    _,ds=subsets(q,r['smith']);ex=exceptional(ds);ls=r['limits'];oc=ls['op_cap'];pc=ls['prime_cap'];ec=ls['exponent_cap']
    if any(type(x) is not int for x in (oc,pc,ec)) or not 1<=oc<=10**8 or not 1<=pc<=8192 or not 1<=ec<=1024:raise ValueError('replay budget')
    if r['exceptional_primes']!=[[p,e] for p,e in ex.items()]:raise ValueError('exceptional prime mismatch')
    v=L.minima(ds,d,k,ex,op_cap=oc,prime_cap=pc,exponent_cap=ec,seconds=120,polys_fn=polys)
    if any(r.get(a)!=x for a,x in v.items()) or r['patterns']!=[x['pattern'] for x in v['minima']]:raise ValueError('affine minimum bank mismatch')
    return ds,v['minima']

def verify(q,r):
    try:recover(q,r);return True
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,ArithmeticError,L.Limit):return False

def pattern(q,m,x):
    d,forms=parse(q)
    if type(m) is not int or m<2 or type(x) is not list or len(x)!=d or any(type(v) is not int for v in x):raise ValueError('witness')
    return sum(1<<i for i,a in enumerate(forms) if (sum(u*v for u,v in zip(a[:-1],x))+a[-1])%m==0)

def sample(q,r,mask,m,tries=2000):
    d,forms=parse(q);rows=[a for i,a in enumerate(forms) if mask>>i&1];(diag,b,z),V=descriptor(rows,d,r['smith'][mask],True);rng=Random(mask+m)
    if z%m:return None
    data=[]
    for j in range(d):
        if j>=len(diag):data.append((0,1,m));continue
        g=gcd(m,diag[j]);n=m//g
        if b[j]%g:return None
        off=(b[j]//g*pow(diag[j]//g,-1,n))%n if n>1 else 0;data.append((off,n,g))
    for i in range(tries):
        zs=[a+n*(rng.randrange(g) if i else min(1,g-1)) for a,n,g in data];x=[sum(a*b for a,b in zip(row,zs))%m for row in V]
        if pattern(q,m,x)==mask:return x
    return None

def decide(q,r,formula):
    ds,mins=recover(q,r);d,forms=parse(q);k=len(forms);B.formula_eval(formula,0,k);bad=[a for a in mins if not B.formula_eval(formula,a['pattern'],k)]
    if not bad:return {'status':'PROVED_UNIVERSAL_AFFINE_DIVISIBILITY','patterns_checked':len(mins)}
    a=min(bad,key=lambda x:(x['modulus'],x['pattern']));m,p=a['modulus'],a['pattern'];n=exact_counts(ds,d,k,m)[p]
    if n<=0:raise ArithmeticError('positive count required')
    return {'status':'REFUTED_UNIVERSAL_AFFINE_DIVISIBILITY','minimum_modulus':m,'pattern':p,'exact_count_at_modulus':n,'witness':sample(q,r,p,m),'factors':a['factors']}

def discover(q,r,max_laws=10000):
    _,mins=recover(q,r);return {'schema':'rf.m281.affine_discovery.v1','request_sha256':digest(q),'bank_sha256':digest(r),**B.classify_implications(len(q['forms']),[x['pattern'] for x in mins],max_laws)}
