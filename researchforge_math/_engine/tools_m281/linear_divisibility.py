"""Complete parametric theory of m | A_i*x (all integer x, all m>=2).
Smith reduction -> exact kernel counts -> subset Möbius inversion -> prime-power
polynomial tails -> finite prime replacement -> minimum counterexample moduli.
Every reduction is replayed using elementary integer row/column operations.
No external CAS; bounded input and explicit UNKNOWN on resource exhaustion.
"""
from math import gcd,prod,isqrt
from random import Random
from time import monotonic
from tools_m225.common import digest
from . import crt,boolean_divisibility as B
SCHEMA='rf.m281.linear_divisibility.v1'
class Limit(Exception):pass

def parse(q):
    if type(q) is not dict or set(q)!={'variables','forms'}:raise ValueError('fields')
    d=q['variables'];forms=q['forms']
    if type(d) is not int or not 1<=d<=5 or type(forms) is not list or not 1<=len(forms)<=10 or any(type(r) is not list or len(r)!=d or any(type(x) is not int or abs(x)>64 for x in r) for r in forms):raise ValueError('linear bank dimensions/coefficients')
    return d,forms

def op(A,d,o,V=None):
    typ,axis,i,*rest=o;n=len(A) if axis=='r' else d
    if typ not in ('swap','add','neg') or axis not in ('r','c') or type(i) is not int or not 0<=i<n:raise ValueError('operation')
    if typ=='neg':
        if rest:raise ValueError('neg')
        if axis=='r':A[i]=[-x for x in A[i]]
        else:
            for row in A:row[i]=-row[i]
            if V is not None:
                for row in V:row[i]=-row[i]
        return
    if len(rest)!=(1 if typ=='swap' else 2):raise ValueError('operation arity')
    j=rest[0]
    if type(j) is not int or not 0<=j<n or j==i:raise ValueError('operation index')
    if typ=='swap':
        if axis=='r':A[i],A[j]=A[j],A[i]
        else:
            for row in A:row[i],row[j]=row[j],row[i]
            if V is not None:
                for row in V:row[i],row[j]=row[j],row[i]
    else:
        c=rest[1]
        if type(c) is not int or c.bit_length()>1024 or not c:raise ValueError('multiplier')
        if axis=='r':A[i]=[a+c*b for a,b in zip(A[i],A[j])]
        else:
            for row in A:row[i]+=c*row[j]
            if V is not None:
                for row in V:row[i]+=c*row[j]

def diagonal(A,d):
    n=len(A);diag=[]
    for i in range(n):
        for j in range(d):
            if i!=j and A[i][j]:raise ValueError('not diagonal')
    for i in range(min(n,d)):
        a=A[i][i]
        if a<0 or (a and i and not A[i-1][i-1]) or (a and diag and a%diag[-1]):raise ValueError('not Smith invariant factors')
        if a:diag.append(a)
    return diag

def smith(rows,d,cap=4096):
    A=[r[:] for r in rows];n=len(A);ops=[]
    def do(typ,axis,i,*rest):
        if len(ops)>=cap:raise Limit('smith operations')
        o=[typ,axis,i,*rest];op(A,d,o);ops.append(o)
        if any(x.bit_length()>1024 for r in A for x in r):raise Limit('smith coefficient budget')
    for k in range(min(n,d)):
        nz=[(abs(A[i][j]),i,j) for i in range(k,n) for j in range(k,d) if A[i][j]]
        if not nz:break
        _,i,j=min(nz)
        if i!=k:do('swap','r',i,k)
        if j!=k:do('swap','c',j,k)
        while True:
            if A[k][k]<0:do('neg','r',k)
            pivot=A[k][k];changed=False
            for i in range(k+1,n):
                if A[i][k]:
                    v=A[i][k]//pivot
                    if v:do('add','r',i,k,-v)
                    if A[i][k]:do('swap','r',i,k);changed=True;break
            if changed:continue
            for j in range(k+1,d):
                if A[k][j]:
                    v=A[k][j]//pivot
                    if v:do('add','c',j,k,-v)
                    if A[k][j]:do('swap','c',j,k);changed=True;break
            if changed:continue
            # Both pivot row and column now clear. Enforce divisibility of the
            # entire residual block. The next Euclidean cycle strictly reduces
            # the pivot when a nondivisible entry is brought into its row.
            bad=next(((i,j) for i in range(k+1,n) for j in range(k+1,d) if A[i][j]%pivot),None)
            if bad is None:break
            do('add','r',k,bad[0],1)
    return {'diag':diagonal(A,d),'ops':ops}

def smith_verify(rows,d,cert,transform=False):
    A=[r[:] for r in rows];V=[[int(i==j) for j in range(d)] for i in range(d)] if transform else None
    if type(cert) is not dict or set(cert)!={'diag','ops'} or type(cert['ops']) is not list or len(cert['ops'])>4096:raise ValueError('Smith certificate')
    for o in cert['ops']:
        op(A,d,o,V)
        if any(x.bit_length()>1024 for r in A for x in r) or (V is not None and any(x.bit_length()>4096 for r in V for x in r)):raise ValueError('Smith replay budget')
    diag=diagonal(A,d)
    if cert['diag']!=diag:raise ValueError('Smith diagonal mismatch')
    return (diag,V) if transform else diag

def subsets(q,certs=None):
    d,forms=parse(q);out=[];diags=[];k=len(forms)
    if certs is not None and (type(certs) is not list or len(certs)!=1<<k):raise ValueError('Smith subset coverage')
    for s in range(1<<k):
        a=[r for j,r in enumerate(forms) if s>>j&1];c=smith(a,d) if certs is None else certs[s];diag=smith_verify(a,d,c);out.append(c);diags.append(diag)
    return out,diags

def exceptional(diags):
    es={}
    for n in {a for row in diags for a in row if a>1}:
        if n>10**9:raise Limit('invariant factor exceeds exact trial-factorization budget')
        for p,q in crt.factor(n).items():
            e=0
            while q>1:e+=1;q//=p
            es[p]=max(es.get(p,0),e)
    return dict(sorted(es.items()))

def mobius(rows,k):
    out=[r[:] for r in rows]
    for i in range(k):
        b=1<<i
        for m in range(1<<k):
            if not m&b:out[m]=[a-z for a,z in zip(out[m],out[m|b])]
    return out

def polys(diags,d,k,p=None,t=None):
    # For fixed p^t, row kernel count is (p^t)^(d-rank) * product gcd(p^t,s).
    # For tails, p^t includes every p-part of each s; t=None.
    ks=[]
    for diag in diags:
        c=1
        if p is not None:
            for a in diag:
                if t is None:
                    while a%p==0:c*=p;a//=p
                else:c*=gcd(a,p**t)
        v=[0]*(d+1);v[d-len(diag)]=c;ks.append(v)
    return mobius(ks,k)

def coeff_bound(cs):
    i=next((i for i in reversed(range(len(cs))) if cs[i]),None)
    if i is None:return 0
    if cs[i]<0:raise ArithmeticError('negative leading count coefficient')
    return 1+sum(abs(x) for x in cs[:i])//cs[i]

def evalpoly(cs,x):
    y=0
    for c in reversed(cs):y=y*x+c
    return y

def exact_counts(diags,d,k,m):
    values=[[m**(d-len(s))*prod(gcd(m,a) for a in s)] for s in diags];out=[v[0] for v in mobius(values,k)]
    if any(v<0 for v in out) or sum(out)!=m**d:raise ArithmeticError('invalid count inversion')
    return out

def pool(ex,bound,k,cap=4096):
    if bound>100000:raise Limit('generic root bound')
    # Trial division here is on at most 100k-sized candidates, not arbitrary D.
    def prime(n):return n>=2 and (n==2 or n%2==1 and all(n%j for j in range(3,isqrt(n)+1,2)))
    xs=set(ex);large=0;n=2
    while large<k:
        if n>200000 or len(xs)>cap:raise Limit('prime pool')
        if n not in ex and prime(n):
            xs.add(n)
            if n>=bound:large+=1
        n=3 if n==2 else n+2
    return sorted(xs)

def local_minima(diags,d,k,p,E,cap=256,*,polys_fn=polys):
    tail=polys_fn(diags,d,k,p);possible={m for m,cs in enumerate(tail) if coeff_bound(cs)};bound=max([1]+[coeff_bound(tail[m]) for m in possible]);seen={}
    if E>cap:raise Limit('valuation exponent budget')
    # Counts for every exponent up through saturation. If a pattern has a
    # nonzero tail polynomial, positivity is guaranteed above the root bound.
    for t in range(1,cap+1):
        z=p**t
        if t<=E:cs=polys_fn(diags,d,k,p,t)
        else:cs=tail
        counts=[evalpoly(c,z) for c in cs]
        if any(v<0 for v in counts) or sum(counts)!=z**d:raise ArithmeticError('local count')
        for m,c in enumerate(counts):
            if c:seen.setdefault(m,t)
        if t>=E and possible<=seen.keys():return seen
        if t>E and z>=bound:raise ArithmeticError('root bound inconsistent')
    raise Limit('local exponent cap')

def minima(diags,d,k,ex,*,op_cap=15000000,prime_cap=4096,exponent_cap=256,seconds=90,polys_fn=polys):
    generic=polys_fn(diags,d,k);bound=max([1]+[coeff_bound(cs) for cs in generic]);ps=pool(ex,bound,k,prime_cap);best={};local=[];ops=0;deadline=monotonic()+seconds
    for p in ps:
        if monotonic()>deadline:raise Limit('time budget')
        ts=local_minima(diags,d,k,p,ex.get(p,0),exponent_cap,polys_fn=polys_fn);local.append([p,[[m,t] for m,t in sorted(ts.items())]])
        old=best.copy();powers={m:p**t for m,t in ts.items()}
        for m,t in ts.items():
            z=powers[m];entry=(z,[[p,t,m]])
            if m not in best or z<best[m][0]:best[m]=entry
        for a,(cost,path) in old.items():
            for m,t in ts.items():
                ops+=1
                if ops>op_cap:raise Limit('minimum-modulus DP budget')
                h=a&m
                if h==a:continue
                z=cost*powers[m]
                if h not in best or z<best[h][0]:best[h]=(z,path+[[p,t,m]])
    return {'generic_bound':bound,'prime_pool':ps,'local_minimum_exponents':local,'operations':ops,'minima':[{'pattern':m,'modulus':z,'factors':path} for m,(z,path) in sorted(best.items())]}

def solve(q,seconds=90,op_cap=15000000,prime_cap=4096,exponent_cap=256):
    d,forms=parse(q);k=len(forms);meta={'schema':SCHEMA,'request_sha256':digest(q),'limits':{'seconds':seconds,'op_cap':op_cap,'prime_cap':prime_cap,'exponent_cap':exponent_cap}}
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(op_cap) is not int or not 1<=op_cap<=10**8 or type(prime_cap) is not int or not 1<=prime_cap<=8192 or type(exponent_cap) is not int or not 1<=exponent_cap<=1024:raise ValueError('budget')
    try:
        cs,ds=subsets(q);ex=exceptional(ds);v=minima(ds,d,k,ex,op_cap=op_cap,prime_cap=prime_cap,exponent_cap=exponent_cap,seconds=seconds)
        return {**meta,'status':'COMPLETE','smith':cs,'exceptional_primes':[[p,e] for p,e in ex.items()],**v,'patterns':[x['pattern'] for x in v['minima']]}
    except Limit as e:return {**meta,'status':'UNKNOWN_BUDGET','reason':str(e)}

def recover(q,r):
    d,forms=parse(q);k=len(forms)
    if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status']!='COMPLETE':raise ValueError('complete bank required')
    _,ds=subsets(q,r['smith']);ex=exceptional(ds);ls=r['limits'];op_cap=ls['op_cap'];pc=ls['prime_cap'];ec=ls['exponent_cap']
    if any(type(x) is not int for x in (op_cap,pc,ec)) or not 1<=op_cap<=10**8 or not 1<=pc<=8192 or not 1<=ec<=1024:raise ValueError('replay budget')
    if r['exceptional_primes']!=[[p,e] for p,e in ex.items()]:raise ValueError('exceptional primes')
    v=minima(ds,d,k,ex,op_cap=op_cap,prime_cap=pc,exponent_cap=ec,seconds=120)
    if any(r.get(a)!=x for a,x in v.items()) or r['patterns']!=[x['pattern'] for x in v['minima']]:raise ValueError('minimum bank mismatch')
    return ds,v['minima']

def verify(q,r):
    try:recover(q,r);return True
    except (ValueError,TypeError,IndexError,KeyError,OverflowError,ArithmeticError,Limit):return False

def pattern(q,m,x):
    d,forms=parse(q)
    if type(m) is not int or m<2 or type(x) is not list or len(x)!=d or any(type(a) is not int for a in x):raise ValueError('witness')
    return sum(1<<i for i,a in enumerate(forms) if sum(u*v for u,v in zip(a,x))%m==0)

def sample(q,r,mask,m,tries=2000):
    """Optional constructive witness; exact positive count is authoritative even
    when deterministic bounded kernel sampling fails. No false nonexistence.
    """
    d,forms=parse(q);rows=[a for i,a in enumerate(forms) if mask>>i&1];diag,V=smith_verify(rows,d,r['smith'][mask],True);rng=Random(mask+m)
    for i in range(tries):
        z=[]
        for j in range(d):
            g=gcd(m,diag[j]) if j<len(diag) else m;z.append((m//g)*(rng.randrange(g) if i else min(1,g-1)))
        x=[sum(a*b for a,b in zip(row,z))%m for row in V]
        if pattern(q,m,x)==mask:return x
    return None

def decide(q,r,formula):
    ds,mins=recover(q,r);d,forms=parse(q);k=len(forms);B.formula_eval(formula,0,k)
    bad=[a for a in mins if not B.formula_eval(formula,a['pattern'],k)]
    if not bad:return {'status':'PROVED_UNIVERSAL_LINEAR_DIVISIBILITY','patterns_checked':len(mins)}
    a=min(bad,key=lambda x:(x['modulus'],x['pattern']));m=a['modulus'];p=a['pattern'];count=exact_counts(ds,d,k,m)[p]
    if count<=0:raise ArithmeticError('positive existence count required')
    return {'status':'REFUTED_UNIVERSAL_LINEAR_DIVISIBILITY','minimum_modulus':m,'pattern':p,'exact_count_at_modulus':count,'witness':sample(q,r,p,m),'factors':a['factors']}

def discover(q,r,max_laws=10000):
    _,mins=recover(q,r);return {'schema':'rf.m281.linear_discovery.v1','request_sha256':digest(q),'bank_sha256':digest(r),**B.classify_implications(len(q['forms']),[a['pattern'] for a in mins],max_laws)}
