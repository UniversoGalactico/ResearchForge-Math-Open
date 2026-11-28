"""Weighted polynomial ideal certificates for universal positive divisibility.
Integer Smith certificates find the minimal saturation multiplier within a
bounded product/monomial basis; no-span is a proof-class obstruction only.
If several identities cover every prime dividing m, the sequent is proved.
Otherwise bounded p-adic lifting searches for an actual integer countermodel.
"""
from math import gcd,lcm,comb
from time import monotonic
from itertools import combinations_with_replacement
from tools_m225.common import digest
from . import linear_divisibility as L,crt,polynomial_modular as P
SCHEMA='rf.m281.polynomial_ideal.v1'
MAX_TERMS=4096;MAX_ROWS=220;MAX_COLS=300;MAX_PRODUCTS=256

def poly(raw,d):
    if type(raw) is not list or len(raw)>128:raise ValueError('polynomial terms')
    out={}
    for c,e in raw:
        if type(c) is not int or c.bit_length()>64 or type(e) is not list or len(e)!=d or any(type(x) is not int or x<0 for x in e) or sum(e)>8:raise ValueError('polynomial term')
        e=tuple(e);out[e]=out.get(e,0)+c
    return {e:c for e,c in out.items() if c}

def parse(q):
    if type(q) is not dict or set(q)!={'variables','premises','goal','degree','extra_weight'}:raise ValueError('fields')
    d=q['variables'];ps=q['premises'];D=q['degree'];extra=q['extra_weight']
    if type(d) is not int or not 1<=d<=4 or type(D) is not int or not 0<=D<=8 or comb(d+D,D)>MAX_ROWS or type(extra) is not int or not 0<=extra<=4 or type(ps) is not list or len(ps)>8:raise ValueError('dimensions')
    def atom(a):
        if type(a) is not dict or set(a)!={'polynomial','power'} or type(a['power']) is not int or not 1<=a['power']<=8:raise ValueError('atom')
        return poly(a['polynomial'],d),a['power']
    gs=[atom(a) for a in ps];g,e=atom(q['goal'])
    if degree(g)>D:raise ValueError('goal degree exceeds certificate bound')
    return d,gs,g,e,D,extra

def degree(p):return max((sum(e) for e in p),default=0)
def mul(a,b):
    c={}
    for e,x in a.items():
        for f,y in b.items():
            m=tuple(u+v for u,v in zip(e,f));c[m]=c.get(m,0)+x*y
    if len(c)>MAX_TERMS or any(x.bit_length()>512 for x in c.values()):raise L.Limit('polynomial product cap')
    return {e:v for e,v in c.items() if v}

def monomials(d,D):
    for n in range(D+1):
        for v in combinations_with_replacement(range(d),n):
            yield tuple(v.count(i) for i in range(d))

def product_basis(d,ps,w,D):
    # Enumerate only minimal exponent vectors crossing the required weight.
    # Every omitted higher product is a polynomial multiple of one of these.
    exponents=[];n=len(ps);visits=0
    def visit(i,counts,weight,deg):
        nonlocal visits
        visits+=1
        if visits>100000:raise L.Limit('product enumeration')
        if deg>D:return
        if weight>=w:
            full=counts+[0]*(n-i)
            if all(not a or weight-ps[j][1]<w for j,a in enumerate(full)):
                if len(exponents)>=MAX_PRODUCTS:raise L.Limit('product count')
                exponents.append(full)
            return
        if i==n:return
        p,e=ps[i]
        cap=(w-weight+e-1)//e if p else 0
        for a in range(cap+1):visit(i+1,counts+[a],weight+a*e,deg+a*degree(p))
    visit(0,[],0,0)
    basis=[];ident=[];rows=list(monomials(d,D));ix={m:i for i,m in enumerate(rows)}
    for counts in sorted(exponents):
        p={(0,)*d:1};weight=sum(a*e for a,(_,e) in zip(counts,ps))
        for a,(f,e) in zip(counts,ps):
            for _ in range(a):p=mul(p,f)
        if not p:continue
        for m in monomials(d,D-degree(p)):
            if len(basis)>=MAX_COLS:raise L.Limit('ideal column cap')
            col={ix[tuple(a+b for a,b in zip(e,m))]:c for e,c in p.items()};basis.append(col);ident.append((counts,list(m),weight))
    # Row order is deterministic and includes all monomials up to degree D.
    return rows,basis,ident

def matrix(rows,basis):return [[c.get(i,0) for c in basis] for i in range(len(rows))]

def transform_rhs(b,ops):
    v=b[:]
    for o in ops:
        typ,axis,i,*rest=o
        if axis=='c':continue
        if typ=='neg':v[i]=-v[i]
        elif typ=='swap':j=rest[0];v[i],v[j]=v[j],v[i]
        else:j,c=rest;v[i]+=c*v[j]
        if any(x.bit_length()>4096 for x in v):raise L.Limit('ideal RHS cap')
    return v

def inverse_columns(z,ops):
    x=z[:]
    # A' = A C1 ... Cn, so original solution x=C1...Cn z.
    for o in reversed(ops):
        typ,axis,i,*rest=o
        if axis=='r':continue
        if typ=='neg':x[i]=-x[i]
        elif typ=='swap':j=rest[0];x[i],x[j]=x[j],x[i]
        else:j,c=rest;x[j]+=c*x[i]
        if any(v.bit_length()>4096 for v in x):raise L.Limit('ideal coefficient cap')
    return x

def certificate(d,ps,g,D,w,cert=None):
    rows,cols,ids=product_basis(d,ps,w,D);A=matrix(rows,cols);b=[g.get(m,0) for m in rows]
    c=L.smith(A,len(cols)) if cert is None else cert
    diag=L.smith_verify(A,len(cols),c);v=transform_rhs(b,c['ops']);r=len(diag)
    if any(v[r:]):
        return {'weight':w,'status':'NO_RATIONAL_SPAN','rows':len(rows),'columns':len(cols),'smith':c,'obstruction_row':next(i for i in range(r,len(v)) if v[i])}
    mult=lcm(*(s//gcd(s,h) for s,h in zip(diag,v)),1)
    z=[mult*h//s for s,h in zip(diag,v)]+[0]*(len(cols)-r);x=inverse_columns(z,c['ops']);lhs=[sum(a.get(i,0)*u for a,u in zip(cols,x)) for i in range(len(rows))]
    if lhs!=[mult*h for h in b]:raise ArithmeticError('polynomial identity mismatch')
    return {'weight':w,'status':'IDENTITY','rows':len(rows),'columns':len(cols),'smith':c,'multiplier':mult,
            'terms':[{'coefficient':u,'premise_powers':a,'monomial':m,'weight':t} for u,(a,m,t) in zip(x,ids) if u]}

def vp(n,p):
    if not n:raise ValueError('valuation of zero')
    n=abs(n);v=0
    while n%p==0:v+=1;n//=p
    return v

def covers(identity,p,e):
    v=vp(identity['multiplier'],p)
    return all(a['weight']>=e and vp(a['coefficient'],p)+a['weight']-e>=v for a in identity['terms'])

def coverage(identities,e):
    ids=[(i,a) for i,a in enumerate(identities) if a['status']=='IDENTITY']
    if not ids:return None
    # Coprime coverage always valid because every term weight >= e. We need
    # only factor one anchor multiplier, never every other multiplier.
    i,anchor=min(ids,key=lambda x:x[1]['multiplier']);c=anchor['multiplier']
    if c>10**9:return {'anchor':i,'unresolved_factorization':True,'prime_coverage':[],'unresolved_primes':[]}
    primes=list(crt.factor(c)) if c>1 else [];ok=[];un=[]
    for p in primes:
        j=next((j for j,a in ids if covers(a,p,e)),None)
        if j is None:un.append(p)
        else:ok.append([p,j])
    return {'anchor':i,'unresolved_factorization':False,'prime_coverage':ok,'unresolved_primes':un}

def check_witness(d,ps,g,e,r):
    try:
        m=r['modulus'];x=r['row']
        return type(m) is int and 2<=m and m.bit_length()<=256 and type(x) is list and len(x)==d and all(type(v) is int and v.bit_length()<=4096 for v in x) and all(P.holds([(c,es) for es,c in f.items()],m**w,x) for f,w in ps) and not P.holds([(c,es) for es,c in g.items()],m**e,x)
    except (ValueError,TypeError,KeyError,IndexError):return False

def lift_search(d,ps,g,e,primes,cap=100000,seconds=5):
    # For a positive conclusion failure, some prime power dividing a composite
    # counterexample already refutes the implication. Small p-adic search is
    # exact on each completed domain; never extrapolate to unsearched primes.
    gp=[(c,es) for es,c in g.items()];polys=[([(c,es) for es,c in f.items()],w) for f,w in ps];depthmax=max([e]+[w for _,w in ps]);nodes=0;deadline=monotonic()+seconds;completed=[];found=None
    for p,t in sorted({(p,t) for p in primes if p<=10000 for t in range(1,5)},key=lambda x:(x[0]**x[1],x[0])):
        depth=t*depthmax;m=p**t;exhausted=True
        def dfs(j,vec,z):
            nonlocal nodes,exhausted,found
            if j==depth:
                if not P.holds(gp,m**e,vec):found={'modulus':m,'prime':p,'exponent':t,'row':vec[:]}
                return
            for ds in crt.grid([p]*d):
                if nodes>=cap or (nodes%256==0 and monotonic()>=deadline):exhausted=False;return
                nodes+=1;x=[v+z*u for v,u in zip(vec,ds)];h=j+1
                if not all(P.holds(f,p**min(h,t*w),x) for f,w in polys):continue
                # Once the target is true modulo its complete requested power,
                # later digits cannot turn it false. Prune the entire cylinder.
                if h>=t*e and P.holds(gp,m**e,x):continue
                dfs(h,x,z*p)
                if found or not exhausted:return
        dfs(0,[0]*d,1)
        if found:return found,completed,nodes
        if exhausted:completed.append(m)
        else:break
    return found,completed,nodes

def solve(q,seconds=10,node_cap=100000):
    d,ps,g,e,D,extra=parse(q)
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(node_cap) is not int or not 1<=node_cap<=10000000:raise ValueError('budget')
    deadline=monotonic()+seconds;ids=[];stopped=False;cov=None;meta={'schema':SCHEMA,'request_sha256':digest(q)}
    for w in range(e,e+extra+1):
        if monotonic()>=deadline:stopped=True;break
        try:a=certificate(d,ps,g,D,w)
        except L.Limit:stopped=True;break
        ids.append(a);cov=coverage(ids,e)
        if cov is not None and not cov['unresolved_factorization'] and not cov['unresolved_primes']:
            return {**meta,'status':'PROVED_POLYNOMIAL_DIVISIBILITY','identities':ids,'coverage':cov}
    primes=[2,3,5,7,11,13]
    if cov is not None:primes+=cov['unresolved_primes']
    r,completed,nodes=lift_search(d,ps,g,e,primes,node_cap,max(0.001,deadline-monotonic()))
    if r is not None:
        if not check_witness(d,ps,g,e,r):raise ArithmeticError('p-adic witness mismatch')
        return {**meta,'status':'REFUTED_POLYNOMIAL_DIVISIBILITY','witness':r,'identities':ids,'coverage':cov,'searched_moduli':completed,'nodes':nodes}
    return {**meta,'status':'UNKNOWN_WITH_PROOF_CLASS_INFORMATION','identities':ids,'coverage':cov,'basis_budget_exhausted':stopped,'searched_moduli':completed,'nodes':nodes}

def verify(q,r):
    try:
        d,ps,g,e,D,extra=parse(q)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q):return False
        ids=r['identities']
        if type(ids) is not list or len(ids)>extra+1:return False
        for w,a in enumerate(ids,e):
            if a!=certificate(d,ps,g,D,w,a['smith']):return False
        cov=coverage(ids,e)
        if cov!=r['coverage']:return False
        if r['status']=='PROVED_POLYNOMIAL_DIVISIBILITY':return cov is not None and not cov['unresolved_factorization'] and not cov['unresolved_primes']
        if r['status']=='REFUTED_POLYNOMIAL_DIVISIBILITY':return check_witness(d,ps,g,e,r['witness'])
        if r['status']=='UNKNOWN_WITH_PROOF_CLASS_INFORMATION':return not(cov is not None and not cov['unresolved_factorization'] and not cov['unresolved_primes'])
        return False
    except (ValueError,TypeError,IndexError,KeyError,OverflowError,ArithmeticError,L.Limit):return False
