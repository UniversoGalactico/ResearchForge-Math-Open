"""Independent reference algorithms; no imports from ResearchForge.
Small exact domains; intentionally not production solvers. Standard library only.
"""
from itertools import product, combinations
from math import lcm, prod, gcd
from fractions import Fraction
from collections import Counter

class Budget(Exception): pass

def crt_atom(a, row):
    (k,i,j),kind,m,r=a
    if kind!='mod' or k not in ('x','sum','diff','prod'): raise ValueError('atom')
    x,y=row[i],row[j]
    v={'x':x,'sum':x+y,'diff':x-y,'prod':x*y}[k]
    return v%m==r

def crt_full(guards,target,truth,cap=200000):
    ids=sorted({i for a in [*guards,target] for i in a[0][1:]})
    period=lcm(*(a[2] for a in [*guards,target]));size=period**len(ids)
    if size>cap: raise Budget('CRT domain')
    row=[0]*(max(ids)+1);good=bad=0;witness=None
    for ds in product(range(period),repeat=len(ids)):
        for i,v in zip(ids,ds):row[i]=v
        if all(crt_atom(g,row) for g in guards):
            if crt_atom(target,row)==bool(truth):good+=1
            else:bad+=1;witness=witness or dict(zip(map(str,ids),ds))
    return {'status':'REFUTED_INTEGER_SEQUENT' if bad else 'PROVED_PERIODIC_SEQUENT' if good else 'PROVED_VACUOUS_SEQUENT','assignments':size,'good':good,'bad':bad,'witness':witness}

def poly_atom(a,row):
    return sum(c*prod(x**e for x,e in zip(row,es)) for c,es in a['terms'])%a['modulus']==a['residue']

def polynomial_full(q,cap=200000):
    d=q['variables'];atoms=q['atoms'];P=lcm(*(a['modulus'] for a in atoms));size=P**d
    if size>cap:raise Budget('polynomial domain')
    counts=Counter(sum(1<<i for i,a in enumerate(atoms) if poly_atom(a,row)) for row in product(range(P),repeat=d))
    return counts,size

def direct_mask(kind,q,m,row):
    if kind=='divisibility':return sum(1<<i for i,a in enumerate(q['atoms']) if prod(x**e for x,e in zip(row,a[:-1]))%m**a[-1]==0)
    if kind=='weighted':return sum(1<<i for i,a in enumerate(q['atoms']) if (sum(x*c for x,c in zip(row,a['form'][:-1]))+a['form'][-1])%m**a['power']==0)
    d=q['variables'];return sum(1<<i for i,a in enumerate(q['forms']) if (sum(x*c for x,c in zip(row,a[:d]))+(a[d] if kind=='affine' else 0))%m==0)

def direct_counts(kind,q,m,cap=200000):
    E=max((a[-1] for a in q['atoms']),default=1) if kind=='divisibility' else max(a['power'] for a in q['atoms']) if kind=='weighted' else 1
    d=q['variables'];P=m**E;size=P**d
    if size>cap:raise Budget('direct counts')
    return Counter(direct_mask(kind,q,m,row) for row in product(range(P),repeat=d)),size

def det(A):
    """Fraction-free Bareiss with row pivoting, no Smith operations."""
    A=[list(r) for r in A];n=len(A);sign=1;prev=1
    if n==0:return 1
    for j in range(n-1):
        i=next((i for i in range(j,n) if A[i][j]),None)
        if i is None:return 0
        if i!=j:A[i],A[j]=A[j],A[i];sign=-sign
        p=A[j][j]
        for i in range(j+1,n):
            for k in range(j+1,n):
                v=A[i][k]*p-A[i][j]*A[j][k]
                if v%prev:raise ArithmeticError('Bareiss exactness')
                A[i][k]=v//prev
            A[i][j]=0
        prev=p
    return sign*A[-1][-1]

def row_minor_gcd(A,d):
    r=len(A)
    if r>d:return 0
    g=0
    for js in combinations(range(d),r):
        g=gcd(g,det([[row[j] for j in js] for row in A]))
        if g==1:break
    return g

def affine_descriptors(kind,q):
    d=q['variables']
    if kind=='weighted':fs=[(a['form'],a['power']) for a in q['atoms']]
    elif kind=='affine':fs=[(a,1) for a in q['forms']]
    elif kind=='linear':fs=[([*a,0],1) for a in q['forms']]
    else:raise ValueError('kind')
    k=len(fs);E=max(e for _,e in fs);data=[]
    for mask in range(1<<k):
        sel=[fs[i] for i in range(k) if mask>>i&1];rows=[a for a,e in sel];w=sum(e for a,e in sel)
        data.append((w,row_minor_gcd([a[:-1] for a in rows],d),row_minor_gcd(rows,d+1)))
    return d,k,E,data

def affine_counts(desc,m):
    d,k,E,data=desc;domain=m**(d*E);inter=[]
    for s in range(1<<k):
        a=b=1;u=s
        while True:
            w,g,h=data[u];z=m**w
            if g:a=lcm(a,z//gcd(z,g))
            if h:b=lcm(b,z//gcd(z,h))
            if u==0:break
            u=(u-1)&s
        inter.append(domain//a if a==b else 0)
    out=[]
    # Direct inclusion-exclusion over supersets, not the engine's butterfly.
    for s in range(1<<k):
        z=0;free=((1<<k)-1)^s;u=free
        while True:
            z+=(-1 if u.bit_count()%2 else 1)*inter[s|u]
            if u==0:break
            u=(u-1)&free
        out.append(z)
    if any(v<0 for v in out) or sum(out)!=domain:raise ArithmeticError('count partition')
    return out

def solve_square(A,b):
    n=len(b);a=[[Fraction(x) for x in row]+[Fraction(v)] for row,v in zip(A,b)]
    for j in range(n):
        i=next((i for i in range(j,n) if a[i][j]),None)
        if i is None:return None
        a[i],a[j]=a[j],a[i];v=a[j][j];a[j]=[x/v for x in a[j]]
        for i in range(n):
            if i==j or not a[i][j]:continue
            v=a[i][j];a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    return tuple(r[-1] for r in a)

def monomial_local(q,cap=300000):
    """Exact vertex enumeration of bounded normalized valuation cells.
    0<=u_i<=max ceil(e/a_i), epsilon in [0,1]. Strict negative
    predicates use a positive margin epsilon. Every rational witness scales
    to integer valuations at any prime. Bounds preserve all truth patterns.
    """
    d=q['variables'];atoms=q['atoms'];k=len(atoms);n=d+1
    bounds=[max(((a[-1]+a[j]-1)//a[j] for a in atoms if a[j]),default=0) for j in range(d)]+[1]
    base=[]
    for i,u in enumerate(bounds):
        unit=[int(i==j) for j in range(n)];base.extend([(unit,0),([-x for x in unit],-u)])
    local={};steps=0
    for mask in range(1<<k):
        rows=base+[(a[:-1]+[0],a[-1]) if mask>>i&1 else ([-x for x in a[:-1]]+[-1],-a[-1]) for i,a in enumerate(atoms)]
        for ids in combinations(range(len(rows)),n):
            steps+=1
            if steps>cap:raise Budget('vertex count')
            v=solve_square([rows[i][0] for i in ids],[rows[i][1] for i in ids])
            if v is not None and v[-1]>0 and all(sum(x*y for x,y in zip(a,v))>=b for a,b in rows):
                local[mask]=v;break
    global_set=set(local)
    while True:
        z=global_set|{a&b for a in global_set for b in local}
        if z==global_set:break
        global_set=z
    return set(local),global_set,steps

def observed_subsets(q):
    names=q['features'];t=names.index(q['target']);cols=[i for i in range(len(names)) if i!=t];k=len(cols);rows=q['rows'];bad=set();good=[]
    for mask in range(1<<k):
        seen={}
        for row in rows:
            key=tuple(row[i] for j,i in enumerate(cols) if mask>>j&1)
            if key in seen and seen[key]!=row[t]:bad.add(mask);break
            seen[key]=row[t]
    for mask in range(1<<k):
        if mask not in bad and all(mask^(1<<j) in bad for j in range(k) if mask>>j&1):good.append(mask)
    return bad,good

def actual_root_zero_counts(m):
    """Literal leaf-subset and edge-difference enumeration, without T6 cycles."""
    if not 4<=m<=16:raise Budget('tree')
    possible=set();cases=0;domain=set(range(1,m+1))
    for x in range(1,m):
        rest=[y for y in range(1,m) if y!=x]
        for bits in range(1,(1<<len(rest))-1):
            k=bits.bit_count();cases+=1
            diffs=[m,x]+[abs(x-y) if bits>>j&1 else m-y for j,y in enumerate(rest)]
            if set(diffs)==domain:possible.add(k)
    return possible,cases
