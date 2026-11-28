"""Universal mixed-power affine congruences m^e_i | (A_i*x+c_i).
Exact weighted determinantal law: if D_R is the gcd of maximal row minors
of the independent rows R, image size modulo m^E after row scaling is
lcm_R(m^sum(e_i)/gcd(m^sum(e_i),D_R)).  Affine consistency is equality
of the image orders for A and [A|-c].  See the proof in README_M281.md.
Local prime-power tails are max-plus envelopes with integral slopes.
"""
from math import gcd,lcm,prod
from random import Random
from tools_m225.common import digest
from . import linear_divisibility as L,affine_divisibility as A,boolean_divisibility as B,crt
SCHEMA='rf.m281.weighted_divisibility.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'variables','atoms'}:raise ValueError('fields')
    d=q['variables'];raw=q['atoms']
    if type(d) is not int or not 1<=d<=5 or type(raw) is not list or not 1<=len(raw)<=10:raise ValueError('dimensions')
    atoms=[]
    for a in raw:
        if type(a) is not dict or set(a)!={'form','power'} or type(a['power']) is not int or not 1<=a['power']<=8 or type(a['form']) is not list or len(a['form'])!=d+1 or any(type(x) is not int or abs(x)>64 for x in a['form']):raise ValueError('weighted affine atom')
        atoms.append((a['form'],a['power']))
    return d,atoms,max(e for _,e in atoms)

def gcd_cert(rows,d,c):
    diag=L.smith_verify(rows,d,c)
    return diag if len(diag)==len(rows) else None

def subsets(q,certs=None):
    d,atoms,E=parse(q);k=len(atoms);out=[];ds=[]
    if certs is not None and (type(certs) is not list or len(certs)!=1<<k):raise ValueError('subset coverage')
    for s in range(1<<k):
        aa=[x for j,x in enumerate(atoms) if s>>j&1];A0=[r[:-1] for r,e in aa];A1=[r for r,e in aa];w=sum(e for r,e in aa)
        c={'A':L.smith(A0,d),'Aug':L.smith(A1,d+1)} if certs is None else certs[s]
        if type(c) is not dict or set(c)!={'A','Aug'}:raise ValueError('Smith pair')
        ds.append((w,gcd_cert(A0,d,c['A']),gcd_cert(A1,d+1,c['Aug'])));out.append(c)
    return out,ds

def factor_diag(diag):
    if diag is None:return None
    out={}
    for a in diag:
        if a==1:continue
        if a>10**9:raise L.Limit('weighted invariant factor factorization budget')
        for p,z in crt.factor(a).items():
            e=0
            while z>1:e+=1;z//=p
            out[p]=out.get(p,0)+e
    return out

def prepare(ds):
    data=[];ex={}
    for w,a,b in ds:
        fa=factor_diag(a);fb=factor_diag(b);data.append((w,fa,fb))
        for fs in (fa,fb):
            if fs is None:continue
            for p,e in fs.items():ex[p]=max(ex.get(p,0),e+1)
    return data,dict(sorted(ex.items()))

def zeta(values,k,combine):
    out=values[:]
    for j in range(k):
        b=1<<j
        for s in range(1<<k):
            if s&b:out[s]=combine(out[s],out[s^b])
    return out

def envelopes(data,k,p,t,which):
    # At t >= 1 + max valuation, max slope then smallest valuation wins.
    # None is a dependent row set and is never used as a maximal minor.
    v=[(w,0 if p is None else fs.get(p,0)) if fs is not None else (0,0) for w,*f in data for fs in [f[which]]]
    def key(a):return (a[0],-a[1]) if t is None else (t*a[0]-a[1],a[0],-a[1])
    return zeta(v,k,lambda a,b:max(a,b,key=key))

def polys(data,D,k,p=None,t=None):
    ca=envelopes(data,k,p,t,0);cb=envelopes(data,k,p,t,1);rows=[]
    def key(a):return a if t is None else t*a[0]-a[1]
    for a,b in zip(ca,cb):
        row=[0]*(D+1)
        if key(a)==key(b):
            s,v=a
            if not 0<=s<=D:raise ArithmeticError('weighted rank bound')
            row[D-s]=p**v if p is not None else 1
        rows.append(row)
    return L.mobius(rows,k)

def exact_counts(ds,D,k,m):
    def sizes(which):
        a=[]
        for w,*v in ds:
            diag=v[which]
            if diag is None:a.append(1)
            else:
                z=m**w;a.append(z//gcd(z,prod(diag)))
        return zeta(a,k,lcm)
    a=sizes(0);b=sizes(1);domain=m**D
    rows=[[domain//u if u==v else 0] for u,v in zip(a,b)];out=[x[0] for x in L.mobius(rows,k)]
    if any(v<0 for v in out) or sum(out)!=domain:raise ArithmeticError('weighted counts')
    return out

def solve(q,seconds=90,op_cap=15000000,prime_cap=4096,exponent_cap=256):
    d,atoms,E=parse(q);k=len(atoms);D=E*d;meta={'schema':SCHEMA,'request_sha256':digest(q),'max_power':E,'limits':{'seconds':seconds,'op_cap':op_cap,'prime_cap':prime_cap,'exponent_cap':exponent_cap}}
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(op_cap) is not int or not 1<=op_cap<=10**8 or type(prime_cap) is not int or not 1<=prime_cap<=8192 or type(exponent_cap) is not int or not 1<=exponent_cap<=1024:raise ValueError('budget')
    try:
        cs,ds=subsets(q);data,ex=prepare(ds);v=L.minima(data,D,k,ex,op_cap=op_cap,prime_cap=prime_cap,exponent_cap=exponent_cap,seconds=seconds,polys_fn=polys)
        return {**meta,'status':'COMPLETE','smith':cs,'exceptional_primes':[[p,e] for p,e in ex.items()],**v,'patterns':[a['pattern'] for a in v['minima']]}
    except L.Limit as e:return {**meta,'status':'UNKNOWN_BUDGET','reason':str(e)}

def recover(q,r):
    d,atoms,E=parse(q);k=len(atoms)
    if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status']!='COMPLETE' or r['max_power']!=E:raise ValueError('complete weighted bank required')
    _,ds=subsets(q,r['smith']);data,ex=prepare(ds);ls=r['limits'];oc=ls['op_cap'];pc=ls['prime_cap'];ec=ls['exponent_cap']
    if any(type(x) is not int for x in (oc,pc,ec)) or not 1<=oc<=10**8 or not 1<=pc<=8192 or not 1<=ec<=1024:raise ValueError('replay budget')
    if r['exceptional_primes']!=[[p,e] for p,e in ex.items()]:raise ValueError('exceptional prime mismatch')
    v=L.minima(data,E*d,k,ex,op_cap=oc,prime_cap=pc,exponent_cap=ec,seconds=120,polys_fn=polys)
    if any(r.get(a)!=x for a,x in v.items()) or r['patterns']!=[x['pattern'] for x in v['minima']]:raise ValueError('weighted minimum bank mismatch')
    return ds,v['minima']

def verify(q,r):
    try:recover(q,r);return True
    except (TypeError,ValueError,KeyError,IndexError,OverflowError,ArithmeticError,L.Limit):return False

def pattern(q,m,x):
    d,atoms,E=parse(q)
    if type(m) is not int or m<2 or type(x) is not list or len(x)!=d or any(type(a) is not int for a in x):raise ValueError('witness')
    return sum(1<<i for i,(a,e) in enumerate(atoms) if (sum(u*v for u,v in zip(a[:-1],x))+a[-1])%m**e==0)

def sample(q,mask,m,tries=2000):
    d,atoms,E=parse(q);M=m**E
    if M.bit_length()>512:return None
    rows=[[x*m**(E-e)%M for x in a] for i,(a,e) in enumerate(atoms) if mask>>i&1]
    try:
        c=L.smith([a[:-1] for a in rows],d);(diag,b,z),V=A.descriptor(rows,d,c,True)
    except (ValueError,L.Limit):return None
    if z%M:return None
    rng=Random(mask+m);data=[]
    for j in range(d):
        if j>=len(diag):data.append((0,1,M));continue
        g=gcd(M,diag[j]);n=M//g
        if b[j]%g:return None
        off=(b[j]//g*pow(diag[j]//g,-1,n))%n if n>1 else 0;data.append((off,n,g))
    for i in range(tries):
        zs=[a+n*(rng.randrange(g) if i else min(1,g-1)) for a,n,g in data];x=[sum(a*b for a,b in zip(row,zs))%M for row in V]
        if pattern(q,m,x)==mask:return x
    return None

def decide(q,r,formula):
    ds,mins=recover(q,r);d,atoms,E=parse(q);k=len(atoms);B.formula_eval(formula,0,k);bad=[a for a in mins if not B.formula_eval(formula,a['pattern'],k)]
    if not bad:return {'status':'PROVED_UNIVERSAL_WEIGHTED_DIVISIBILITY','patterns_checked':len(mins)}
    a=min(bad,key=lambda x:(x['modulus'],x['pattern']));m,p=a['modulus'],a['pattern'];n=exact_counts(ds,E*d,k,m)[p]
    if n<=0:raise ArithmeticError('positive weighted count required')
    return {'status':'REFUTED_UNIVERSAL_WEIGHTED_DIVISIBILITY','minimum_modulus':m,'pattern':p,'exact_count_at_modulus':n,'witness':sample(q,p,m),'factors':a['factors']}

def discover(q,r,max_laws=10000):
    _,mins=recover(q,r);return {'schema':'rf.m281.weighted_discovery.v1','request_sha256':digest(q),'bank_sha256':digest(r),**B.classify_implications(len(q['atoms']),[a['pattern'] for a in mins],max_laws)}
