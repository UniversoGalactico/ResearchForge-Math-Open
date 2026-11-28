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

class Work:
    """Deterministic operation budget for the complete parametric reference."""
    def __init__(self,limit):self.limit=limit;self.used=0
    def spend(self,n=1):
        self.used+=n
        if self.used>self.limit:raise Budget('complete parametric reference budget')


def factor_positive(n,work):
    """Exact trial factorization; no engine factorization or probabilistic oracle."""
    if n<=0:raise ValueError('factor domain')
    fs={};p=2
    while p*p<=n:
        work.spend()
        while n%p==0:
            work.spend();fs[p]=fs.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:fs[n]=fs.get(n,0)+1
    return fs


def polynomial_counts(desc,prime,factors,work):
    """Independent eventual count polynomials in z=p**t (or generic z).

    For sufficiently large t, the maximal slope dominates each image size;
    within the same slope the smaller valuation dominates. Construct each
    intersection polynomial directly, then use explicit inclusion-exclusion.
    """
    d,k,E,data=desc;D=d*E;n=1<<k;inter=[]
    for s in range(n):
        best=[(0,0),(0,0)];u=s
        while True:
            work.spend()
            w,g,h=data[u]
            for j,a in enumerate((g,h)):
                if a:
                    v=factors[a].get(prime,0) if prime is not None else 0
                    if (w,-v)>best[j]:best[j]=(w,-v)
            if u==0:break
            u=(u-1)&s
        if best[0]==best[1]:
            w,v=best[0]
            if w>D:raise ArithmeticError('rank bound')
            inter.append((D-w,1 if prime is None else prime**(-v)))
        else:inter.append(None)
    out=[]
    for s in range(n):
        c=[0]*(D+1);free=(n-1)^s;u=free
        while True:
            work.spend();z=inter[s|u]
            if z is not None:c[z[0]]+=(-1 if u.bit_count()%2 else 1)*z[1]
            if u==0:break
            u=(u-1)&free
        out.append(c)
    return out


def strict_root_bound(polys):
    """For x>=bound, every nonzero counting polynomial is strictly positive.
    Nonnegative counts for arbitrarily large x imply positive leading sign.
    For x>=1 the lower-degree absolute contribution is at most
    sum(abs(lower))*x**(degree-1)."""
    bound=2
    for cs in polys:
        nz=[i for i,c in enumerate(cs) if c]
        if not nz:continue
        j=nz[-1];lead=cs[j]
        if lead<=0:raise ArithmeticError('negative eventual count')
        if j:bound=max(bound,1+sum(abs(v) for v in cs[:j])//lead)
    return bound


def complete_affine_minima(kind,q,cap=1_000_000,*,return_ranks=False):
    """Complete minimum modulus reference for small parametric banks.

    No Smith transformations, production tail or minimum search is used.
    All exceptions derive from row minors; each local prefix is recomputed
    by independent exact counts. Beyond its explicit tail bound no new
    patterns occur. Every indispensable prime factor kills a distinct
    predicate, so a least modulus needs <=max(1,k) factors; primes above
    the generic bound can be replaced by the first k such generic primes.
    """
    w=Work(cap);d=q['variables'];k=len(q['atoms'] if kind=='weighted' else q['forms'])
    if not 1<=k<=10 or not 1<=d<=5:raise Budget('reference dimensions')
    # Charge minor enumeration (upper estimate) before building descriptors.
    w.spend((1<<k)*max(1,2**(d+1))*(d+1)**3)
    desc=affine_descriptors(kind,q);D=desc[0]*desc[2];data=desc[3]
    fs={g:factor_positive(g,w) for g in sorted({z for _,a,b in data for z in (a,b) if z})}
    ex={p for f in fs.values() for p in f};generic=polynomial_counts(desc,None,fs,w);B=strict_root_bound(generic)
    if B>cap:raise Budget('generic prime range')
    primes=[];large=0;n=2
    while large<max(1,k):
        w.spend();prime=True
        for p in primes:
            if p*p>n:break
            w.spend()
            if n%p==0:prime=False;break
        if prime:
            primes.append(n)
            if n not in ex and n>=B:large+=1
        n=3 if n==2 else n+2
    pool=sorted(set(primes)|ex);local={};global_min={};ranks={};max_exp=0
    for p in pool:
        tail=polynomial_counts(desc,p,fs,w);b=strict_root_bound(tail)
        # For t>all valuations, the largest slope wins strictly.
        t0=1+max((f.get(p,0) for f in fs.values()),default=0)
        t=1;z=p
        while t<t0 or z<b:
            w.spend();z*=p;t+=1
            if z.bit_length()>4096:raise Budget('prime-power bit budget')
        max_exp=max(max_exp,t);local[p]={}
        for e in range(1,t+1):
            w.spend(2*3**k);counts=affine_counts(desc,p**e)
            for m,c in enumerate(counts):
                if c:local[p].setdefault(m,e)
        # Verify exact tail evaluations agree with counts at boundary and
        # include all nonzero eventual patterns.
        if any(sum(a*z**j for j,a in enumerate(cs))!=c for cs,c in zip(tail,counts)):raise ArithmeticError('tail boundary mismatch')
        if any(any(cs) and m not in local[p] for m,cs in enumerate(tail)):raise ArithmeticError('missing eventual pattern')
        old=dict(global_min);oldrank=dict(ranks)
        for m,e in local[p].items():
            cost=p**e;global_min[m]=min(global_min.get(m,cost),cost);ranks[m]=1
            for a,b0 in old.items():
                w.spend();v=a&m;v0=cost*b0;global_min[v]=min(global_min.get(v,v0),v0);ranks[v]=min(ranks.get(v,k+1),oldrank[a]+1)
    details={'work_used':w.used,'generic_root_bound':B,'exceptional_primes':len(ex),'primes_checked':len(pool),'max_exponent_checked':max_exp,'local_minima':sum(len(v) for v in local.values())}
    return (global_min,ranks,details) if return_ranks else (global_min,details)


def monomial_arrangement(q,cap=300000):
    """Complete exact enumeration of *all* common cell-boundary vertices.

    Every feasible normalized valuation pattern has a bounded polyhedron
    with a positive-epsilon point. Maximizing epsilon achieves a vertex.
    The inequalities defining that cell use a subset of these hyperplanes.
    Conversely any point accepted here realizes its literal truth pattern.
    This enumerates each boundary intersection once rather than per pattern.
    """
    d=q['variables'];atoms=q['atoms'];n=d+1;k=len(atoms);w=Work(cap)
    bounds=[max(((a[-1]+a[j]-1)//a[j] for a in atoms if a[j]),default=0) for j in range(d)]+[1]
    faces=set()
    for i,u in enumerate(bounds):
        unit=tuple(int(i==j) for j in range(n));faces.add((unit,0));faces.add((unit,u))
    for a in atoms:
        faces.add((tuple(a[:-1]+[0]),a[-1]));faces.add((tuple(a[:-1]+[1]),a[-1]))
    faces=sorted(faces);local={};nonsingular=0;accepted=0
    for ids in combinations(range(len(faces)),n):
        w.spend();v=solve_square([faces[i][0] for i in ids],[faces[i][1] for i in ids])
        if v is None:continue
        nonsingular+=1
        if v[-1]<=0 or any(not 0<=x<=b for x,b in zip(v,bounds)):continue
        mask=0
        for i,a in enumerate(atoms):
            z=sum(x*y for x,y in zip(a[:-1],v))
            if z>=a[-1]:mask|=1<<i
            elif z+v[-1]>a[-1]:break
        else:
            local.setdefault(mask,v);accepted+=1
    glob=set(local)
    while True:
        w.spend(len(glob)*len(local));z=glob|{a&b for a in glob for b in local}
        if z==glob:break
        glob=z
    return set(local),glob,{'work_used':w.used,'hyperplanes':len(faces),'nonsingular_vertices':nonsingular,'accepted_vertex_occurrences':accepted}


def monomial_minima(q,cap=1_000_000):
    """Find exact local exponents from complete arrangement truth set, then
    combine smallest distinct primes. No reported layer or native DP is used."""
    local,glob,details=monomial_arrangement(q,cap=cap);work=Work(cap-details['work_used']);d=q['variables'];k=len(q['atoms']);atoms=q['atoms'];found={};t=0
    while set(found)!=local:
        t+=1
        bounds=[max(((a[-1]*t+a[j]-1)//a[j] for a in atoms if a[j]),default=0) for j in range(d)]
        work.spend(prod(b+1 for b in bounds))
        for v in product(*(range(b+1) for b in bounds)):
            mask=sum(1<<i for i,a in enumerate(atoms) if sum(x*y for x,y in zip(a[:-1],v))>=a[-1]*t)
            found.setdefault(mask,t)
        if not set(found)<=local:raise ArithmeticError('arrangement/layer disagreement')
    primes=[];n=2
    while len(primes)<k:
        if all(n%p for p in primes if p*p<=n):primes.append(n)
        n+=1
    best={};rank={}
    for p in primes:
        prior=dict(best);oldrank=dict(rank)
        for a,e in found.items():
            z=p**e;best[a]=min(best.get(a,z),z);rank[a]=1
            for b,c in prior.items():
                work.spend();m=a&b;best[m]=min(best.get(m,z*c),z*c);rank[m]=min(rank.get(m,k+1),oldrank[b]+1)
    if set(best)!=glob:raise ArithmeticError('incomplete global products')
    return best,rank,{'work_used':details['work_used']+work.used,'max_local_exponent':t,'local_patterns':len(local),'global_patterns':len(glob),'first_primes':primes}


def ideal_identity_check(q,r,cap=200000):
    """Independent sparse polynomial expansion and prime coverage verification.
    Proves an explicit identity, not optimality of the bounded proof search."""
    w=Work(cap);d=q['variables'];e=q['goal']['power'];z=(0,)*d
    def poly(ts):
        out=Counter()
        for c,v in ts:out[tuple(v)]+=c
        return {k:v for k,v in out.items() if v}
    def mul(a,b):
        w.spend(len(a)*len(b));o=Counter()
        for a0,x in a.items():
            for b0,y in b.items():o[tuple(i+j for i,j in zip(a0,b0))]+=x*y
        return {k:v for k,v in o.items() if v}
    def v_p(n,p):
        n=abs(n);v=0
        if not n:raise ValueError('zero coefficient in identity')
        while n%p==0:n//=p;v+=1
        return v
    ps=[poly(a['polynomial']) for a in q['premises']];g=poly(q['goal']['polynomial']);es=[a['power'] for a in q['premises']]
    if r['status']=='REFUTED_POLYNOMIAL_DIVISIBILITY':
        x=r['witness']['row'];m=r['witness']['modulus']
        def val(p):return sum(c*prod(v**j for v,j in zip(x,k)) for k,c in p.items())
        return all(val(p)%m**k==0 for p,k in zip(ps,es)) and val(g)%m**e!=0,{'coverage':'concrete_integer_counterexample','work_used':w.used}
    if r['status']!='PROVED_POLYNOMIAL_DIVISIBILITY':raise Budget('not a proved or refuted ideal claim')
    ids=[]
    for a in r['identities']:
        if a['status']!='IDENTITY':continue
        c=a['multiplier'];out=Counter();ts=[]
        for term in a['terms']:
            coef=term['coefficient'];p={tuple(term['monomial']):coef};power=term['premise_powers'];weight=sum(i*j for i,j in zip(power,es))
            if len(power)!=len(ps) or weight<e or term['weight']!=weight:return False,{'reason':'weight'}
            for f,n in zip(ps,power):
                for _ in range(n):p=mul(p,f)
            out.update(p);ts.append((coef,weight))
        if {k:v for k,v in out.items() if v}!={k:c*v for k,v in g.items() if c*v}:return False,{'reason':'identity'}
        ids.append((c,ts))
    if not ids:return False,{'reason':'no identity'}
    anchor=min(c for c,_ in ids);primes=factor_positive(anchor,w)
    # Any prime not dividing anchor is covered by its weight alone.
    # For anchor primes check independent valuation inequality per term.
    ok=all(any(all(weight-e+v_p(coef,p)>=v_p(c,p) for coef,weight in ts) for c,ts in ids) for p in primes)
    return ok,{'coverage':'explicit_polynomial_identities_and_prime_coverage_not_optimality','identities_checked':len(ids),'exceptional_primes':len(primes),'work_used':w.used}


def linear_tree_check(entry,cap=200000):
    """Independent local semantic replay of one-goal integer cut certificate."""
    s=entry['sequent'];z=entry['result'];d=s['variables'];w=Work(cap)
    if len(s['goals'])!=1:return False,{'reason':'single goal only'}
    g=s['goals'][0];rows=[*s['assumptions'],[-a for a in g[:-1]]+[1-g[-1]]]
    if z['status']=='REFUTED':
        v=z['witness'];return len(v)==d and all(sum(a*b for a,b in zip(r[:-1],v))>=r[-1] for r in rows),{'coverage':'literal_integer_witness','work_used':w.used}
    if z['status']!='PROVED':raise Budget('unresolved linear statement')
    def walk(tree,initial):
        w.spend();rs=list(initial)
        for a in tree['cuts']:
            w.spend();target=a['row']
            if a['rule']=='round':
                src=rs[a['source']];v=gcd(*src[:-1]);expected=[x//v for x in src[:-1]]+[-((-src[-1])//v)] if v>1 else None
            elif a['rule']=='combine':
                if any(weight<=0 for _,weight in a['terms']):return False
                expected=[sum(rs[j][i]*weight for j,weight in a['terms']) for i in range(d+1)]
            else:return False
            if expected!=target:return False
            rs.append(target)
        end=tree['end']
        if 'contradiction' in end:
            a=rs[end['contradiction']];return not any(a[:-1]) and a[-1]>0
        j=end['variable'];b=end['floor'];left=[0]*d;right=[0]*d;left[j]=-1;right[j]=1
        return walk(end['left'],rs+[left+[-b]]) and walk(end['right'],rs+[right+[b+1]])
    return walk(z['proof'],rows),{'coverage':'literal_integer_cut_tree_not_feature_translation','work_used':w.used}


def finite_campaign_check(q,r,cap=200000,refinement=None):
    """Check literal support and witness of every reported M279 law.
    Candidate generation order/grammar completeness remain native checks."""
    rows=sorted(set(map(tuple,q['rows'])));t=q['features'].index(q['target']);laws=r['laws'];base=r if refinement is None else refinement;atoms=base['atoms'];hold=set(base['holdout_indices']);w=Work(cap);cache={};counts=Counter();signatures=set()
    if base['rows']!=[list(v) for v in rows]:return False,{'reason':'record set'}
    def a(i):
        if i not in cache:
            w.spend(len(rows));kind,terms,c,z=atoms[i]
            if any(j==t for j,_ in terms):raise ValueError('direct target leakage')
            vals=[sum(row[j]*v for j,v in terms) for row in rows]
            cache[i]={j for j,v in enumerate(vals) if (v>=c if kind=='ge' else v%c==z if kind=='mod' else v%c!=z if kind=='notmod' else False)}
        return cache[i]
    universe=set(range(len(rows)))
    for l in laws:
        w.spend(len(rows)*max(1,len(l['guards'])));p=universe.copy()
        for j in l['guards']:p &= a(j)
        bad={j for j in p if rows[j][t]!=l['target']};h=p&hold;train=p-h;v=bad&hold
        if refinement is None:
            st='REFUTED_ON_RECORD' if bad else 'VACUOUS_ON_CORPUS' if not p else 'INSUFFICIENT_SUPPORT' if len(train)<q.get('min_support',3) or hold and not h else 'SURVIVES_CORPUS'
            if l['train_support']!=len(train):return False,{'reason':'training support'}
            signatures.add((frozenset(p),l['target']))
        else:
            st='REFUTED_ON_HOLDOUT' if bad else 'SURVIVES_CORPUS' if h else 'NO_HOLDOUT_SUPPORT'
            if bad-hold:return False,{'reason':'refinement failed on training'}
        witness=min(v) if v else min(bad) if bad else None
        if (l['status'],l['support'],l['holdout_support'],l['violations'],l['counterexample'])!=(st,len(p),len(h),len(bad),witness):return False,{'reason':'support/status/witness'}
        counts[st]+=1
    if refinement is None:
        s=r['summary'];ok=s['counts']==dict(counts) and s['distinct_observed_signatures']==len(signatures) and s['universal_proofs']==0 and s['generated']==len(laws)
    else:ok=r['summary']==dict(counts)
    return ok,{'coverage':'declared_records_and_reported_laws_only','laws':len(laws),'rows':len(rows),'work_used':w.used}


def literal_guard(g,row):
    (k,i,j),kind,v,r=g;x=row[i];y=row[j];z={'x':x,'sum':x+y,'diff':x-y,'prod':x*y,'gcd':gcd(x,y)}[k]
    return z>=v if kind=='lo' else z<=v if kind=='hi' else z%v==r if kind=='mod' else False


def finite_frozen_check(q,r,cap=200000,challenge=None,audit=None):
    rows=sorted(set(map(tuple,q['rows'])));t=q['features'].index(q['target']);w=Work(cap);sets={};sigs=set();cs=Counter();laws=r['laws'];chrows=sorted(set(map(tuple,challenge['rows']))) if challenge else None;chsigs=set()
    if challenge:
        if challenge['features']!=q['features'] or challenge['target']!=q['target'] or ({row[:t]+row[t+1:] for row in rows}&{row[:t]+row[t+1:] for row in chrows}):return False,{'reason':'split overlap'}
        if len(audit['results'])!=len(laws):return False,{'reason':'missing audit rows'}
    for j,l in enumerate(laws):
        y=l['target'];gs=l['guards']
        if any(t in g[0][1:] for g in gs):return False,{'reason':'target leakage'}
        w.spend(max(1,len(gs))*len(rows));p=tuple(i for i,row in enumerate(rows) if all(literal_guard(g,row) for g in gs));b=tuple(i for i in p if rows[i][t]!=y);sigs.add((p,y))
        if (l['train_support'],l['train_violations'],l['train_witness'])!=(len(p),len(b),b[0] if b else None):return False,{'reason':'training evidence'}
        if challenge:
            w.spend(max(1,len(gs))*len(chrows));pp=tuple(i for i,row in enumerate(chrows) if all(literal_guard(g,row) for g in gs));bb=tuple(i for i in pp if chrows[i][t]!=y);chsigs.add((pp,y));st='REFUTED_TRAIN' if b else 'REFUTED_CHALLENGE' if bb else 'NO_CROSS_SUPPORT' if not p or not pp else 'INSUFFICIENT_SUPPORT' if min(len(p),len(pp))<q.get('min_support',3) else 'SURVIVES_BOTH_CORPORA';cs[st]+=1
            if audit['results'][j]!=[st,len(pp),len(bb),bb[0] if bb else None]:return False,{'reason':'challenge evidence'}
    ok=r['summary']['generated']==len(laws) and r['summary']['train_observed_signatures']==len(sigs)
    if audit:ok=ok and audit['summary']=={'counts':dict(cs),'challenge_observed_signatures':len(chsigs),'universal_proofs':0}
    return ok,{'coverage':'reported_laws_on_declared_records_only','laws':len(laws),'training_rows':len(rows),'challenge_rows':len(chrows or []),'work_used':w.used}


def box_records(q,cap=200000):
    """Separate evaluator of the finite box AST. Never eval/exec strings."""
    import operator as o
    fs={'add':o.add,'sub':o.sub,'mul':o.mul,'abs':abs,'mod':o.mod,'gcd':gcd,'eq':o.eq,'ge':o.ge,'lt':o.lt,'and':o.and_,'or':o.or_,'not':o.not_};w=Work(cap)
    def evaluate(x,env):
        w.spend()
        if type(x)is int:return x
        if type(x)is str:return env[x]
        return fs[x[0]](*(evaluate(v,env) for v in x[1:]))
    keys=list(q['variables']);ranges=[range(a,b+1) for a,b in q['variables'].values()];rows=[];w.spend(prod(len(r) for r in ranges))
    for p in product(*ranges):
        env=dict(zip(keys,p))
        if 'where' in q and not evaluate(q['where'],env):continue
        for k,v in q['derived'].items():env[k]=evaluate(v,env)
        rows.append([*env.values(),int(evaluate(q['property'],env))])
    return {'features':keys+list(q['derived'])+['target'],'rows':rows,'target':'target',**q.get('campaign',{})},w.used


def rank_summary(k,costs,ranks,cap=1_000_000):
    """Exact independent ternary projection minima; all literal implications."""
    w=Work(cap);pw=[3**j for j in range(k)];size=3**k;w.spend(size);cm=[None]*size;rm=[None]*size
    for p,c in costs.items():
        cells=[0]
        for j in range(k):cells += [a+pw[j]*(2 if p>>j&1 else 1) for a in cells]
        w.spend(len(cells))
        for a in cells:
            cm[a]=c if cm[a] is None else min(cm[a],c);r=ranks[p];rm[a]=r if rm[a] is None else min(rm[a],r)
    hist=Counter();rh=Counter();deep=deep_rank=0;top=[];top_rank=[]
    for idx in range(size):
        ds=[];v=idx
        for _ in range(k):ds.append(v%3);v//=3
        for j,d in enumerate(ds):
            if d:continue
            for y in (0,1):
                w.spend();bad=idx+(2-y)*pw[j];c=cm[bad];r=rm[bad]
                if c is None:continue
                hist[c]+=1;rh[r]+=1;guards=[(i,d-1) for i,d in enumerate(ds) if d];drops=[cm[bad-d*pw[i]] for i,d in enumerate(ds) if d];dr=[rm[bad-d*pw[i]] for i,d in enumerate(ds) if d]
                if all(x<c for x in drops):deep+=1;top.append((c,-len(guards),r))
                if all(x<r for x in dr):deep_rank+=1;top_rank.append((r,-len(guards),c))
    return {'refuted':sum(hist.values()),'minimum_modulus_histogram':[[m,v] for m,v in sorted(hist.items())],'minimum_prime_count_histogram':[[m,v] for m,v in sorted(rh.items())],'threshold_irredundant_count':deep,'prime_threshold_irredundant_count':deep_rank},sorted(top,reverse=True),sorted(top_rank,reverse=True),w.used


def lucas_order(n,certificate,work):
    """Independent bottom-up order proof: a unit of order n-1 implies prime.
    Unlike the native recursive Lucas verifier, do not use its gcd tests.
    """
    if certificate['root']!=n or n<2:return False
    nodes=certificate['nodes'];proved={2};needed={n};count=0
    for p in sorted(map(int,nodes)):
        work.spend();z=nodes[str(p)];fs=z['factors'];a=z['witness'];qs={q for q,e in fs}
        if p<=2 or not 1<a<p or len(qs)!=len(fs) or not qs<=proved or any(e<=0 for _,e in fs) or prod(q**e for q,e in fs)!=p-1:return False
        work.spend(len(qs)+1)
        if pow(a,p-1,p)!=1 or any(pow(a,(p-1)//q,p)==1 for q in qs):return False
        proved.add(p);count+=1
    if n not in proved:return False
    for p in sorted(proved,reverse=True):
        if p in needed and p!=2:needed.update(q for q,e in nodes[str(p)]['factors'])
    return needed==proved if n!=2 else not nodes


def direct_divisors(m,work):
    fs=factor_positive(m,work);ds={1}
    for p,e in fs.items():
        work.spend(len(ds)*(e+1));ds={a*p**i for a in ds for i in range(e+1)}
    return ds


def t6_counts(m,ds):
    # Conditional on the documented T6 classification: interval lengths from
    # mandatory cycle and available reflection pairs. No native T6 imports.
    intervals=[(m//d-2,m//d-2+d-1,1 if d%2==0 else 2) for d in ds if 1<=d<m]
    def exists(k):return any(lo<=k<=hi and (k-lo)%step==0 for lo,hi,step in intervals)
    return exists


def orbit_counts(m,cap):
    """Independent periodic point extraction using f^m by repeated squaring.
    The remaining vertices form the permutation cycles. No native cycle DFS,
    indegree pruning or bitset subset-sum implementation is used.
    """
    w=Work(cap);out=set()
    for x in range(1,m):
        f=[0]+[m-(x if y==x else abs(x-y)) for y in range(1,m)];image=list(range(m));power=f[:];n=m
        while n:
            if n&1:w.spend(m);image=[power[a] for a in image]
            n//=2
            if n:w.spend(m);power=[power[a] for a in power]
        cyc=set(image)-{0};lengths=[];mandatory=None
        if x not in cyc:continue
        while cyc:
            a=next(iter(cyc));v=a;s=0;has=False
            while True:
                cyc.remove(v);has|=v==x;s+=1;v=f[v]
                if v==a:break
            if has:mandatory=s
            else:lengths.append(s)
        reach={mandatory}
        for n in lengths:w.spend(len(reach));reach|={k+n for k in reach}
        out.update(k-1 for k in reach if 2<=k<=m-2)
    return out,w.used


def rooted_collision(mode,q,r,cap):
    w=Work(cap);a,b=r['good'];u,v=r['bad'];m=a+b+2
    def vp(x,p):
        if not x:return None
        n=0
        while x%p==0:w.spend();n+=1;x//=p
        return n
    def sign(x):return int(x>0)-int(x<0)
    def poly(f,a,b):
        w.spend(len(f)+1);return sum(c*a**i*b**j for c,i,j in f)
    def prime_small(x):
        from math import isqrt
        w.spend(max(0,isqrt(x)-1));return x>=2 and all(x%d for d in range(2,isqrt(x)+1))
    def signature(a,b):
        m=a+b+2;g=b-a
        return [m,a%2,b%2,gcd(a,b),gcd(a,m),gcd(b,m),int(prime_small(m)),g%3,g%5,g%7,a%3,a%5,b%3,b%5,vp(a,2),vp(b,2),vp(m,2),gcd(g,m)]
    def base(a,b):
        m=a+b+2;g=b-a
        return {'m':m,'gcd_ab':gcd(a,b),'gcd_am':gcd(a,m),'gcd_bm':gcd(b,m),'gcd_gap_m':gcd(g,m),'v2_a':vp(a,2),'v2_b':vp(b,2),'v2_m':vp(m,2),'prime_m':False,'residues':[[a%k,b%k,m%k,g%k] for k in q['moduli']]}
    if m!=u+v+2 or r['m']!=m or min(a,b,u,v)<1:return False,{'coverage':'invalid root-zero collision'}
    if mode=='rooted-hunt':
        if not q.get('start',424)<=m<=q.get('stop',800):return False,{'coverage':'collision outside declared search interval'}
        ps,used=orbit_counts(m,cap-w.used);w.spend(used);label=r['label'];x=label['hub_x'];A=label['leaves_m'];B=label['leaves_x'];edges=[m,x]+[abs(m-y) for y in A]+[abs(x-y) for y in B]
        ok=sorted([0,m,x,*A,*B])==list(range(m+1)) and sorted(edges)==list(range(1,m+1)) and label['center']==0 and label['hub_m']==m and sorted([len(A),len(B)])==sorted([a,b]) and (a in ps or b in ps) and u not in ps and v not in ps and signature(a,b)==signature(u,v)==r['observables'] and set(r['attainable'])==ps
        return ok,{'coverage':'restricted_root_zero_cycle_model_and_explicit_positive_label_not_GTC','modulus':m,'work_used':w.used}
    if mode=='rooted-bank':
        p=r['prime'];ds=direct_divisors(m,w)
        ok=prime_small(p) and m==6*p and base(a,b)==base(u,v)==r['shared_invariants']
    else:
        p=r['p'];z=r['q'];ds={1,p,z,p*z};ok=prime_small(z) and lucas_order(p,r['p_certificate'],w) and p!=z and m==p*z
        sa=[sign(poly(f,a,b)) for f in q['polynomials']];sb=[sign(poly(f,u,v)) for f in q['polynomials']]
        if mode=='hybrid':ok=ok and base(a,b)==base(u,v)==r['shared_invariants'] and sa==sb==r['signs']
        else:
            va=[vp(poly(z['polynomial'],a,b),z['prime']) for z in q['valuations']];vb=[vp(poly(z['polynomial'],u,v),z['prime']) for z in q['valuations']]
            ok=ok and {'base':base(a,b),'signs':sa,'valuations':va}=={'base':base(u,v),'signs':sb,'valuations':vb}==r['observations']
    test=t6_counts(m,ds);ok=ok and set(r['divisors'])==ds and (test(a) or test(b)) and not (test(u) or test(v))
    return ok,{'coverage':'concrete_collision_conditional_on_GTRE_T6_not_GTC_or_unbounded_family','modulus':m,'work_used':w.used}


def asymptotic_reference(q,r,cap):
    """Reference via complete residues and exact Newton interpolation, not
    the native polynomial substitution or generalized CRT merge.
    """
    w=Work(cap);A,B=q['rays'];L=lcm(*q['moduli'],1);w.spend(L*max(1,q['variables']))
    matches=[t for t in range(L) if all(((a-b)*t+c-d)%L==0 for a,b,c,d in zip(A['slope'],B['slope'],A['offset'],B['offset']))]
    if not matches:return r['status']=='NO_MODULAR_COLLISION',{'coverage':'complete_modular_residue_domain','period':L}
    if r['status']=='NO_MODULAR_COLLISION':return False,{'coverage':'complete_modular_residue_domain','period':L}
    p=r['period'];s=r['residue'];T=r['threshold'];first=r['first'];w.spend(L)
    ok=matches==list(range(s,L,p)) and first>=T and first<T+p and first%p==s
    signs=[];thresholds=[]
    for f,cert in zip(q['polynomials'],r['polynomial_certificates']):
        D=max((sum(e) for c,e in f),default=0);pair=[]
        for ray,z in zip([A,B],cert):
            # Newton forward differences provide coefficients in the binomial
            # basis; independently expand binomial(t,k) as rational polynomial.
            ys=[]
            for t in range(D+1):
                w.spend(len(f)+1);x=[a*t+b for a,b in zip(ray['slope'],ray['offset'])];ys.append(sum(c*prod(v**k for v,k in zip(x,e)) for c,e in f))
            cs=[Fraction(0)]*(D+1);basis=[Fraction(1)];dif=ys
            for k in range(D+1):
                for i,v in enumerate(basis):cs[i]+=v*dif[0]
                dif=[b-a for a,b in zip(dif,dif[1:])];new=[Fraction(0)]*(len(basis)+1)
                for i,v in enumerate(basis):new[i]-=v*k/(k+1);new[i+1]+=v/(k+1)
                basis=new
            while len(cs)>1 and not cs[-1]:cs.pop()
            threshold=1 if len(cs)==1 else 1+sum(abs(v) for v in cs[:-1])//abs(cs[-1]);sgn=int(cs[-1]>0)-int(cs[-1]<0)
            ok=ok and cs==z['coefficients'] and threshold==z['threshold'] and sgn==z['sign'];pair.append(sgn);thresholds.append(threshold)
        signs.append(pair)
    ok=ok and len(q['polynomials'])==len(r['polynomial_certificates']) and T==max([1]+thresholds) and r['status']==('EVENTUAL_COLLISION_PROGRESSION' if all(a==b for a,b in signs) else 'EVENTUAL_SIGN_DISTINCTION')
    return ok,{'coverage':'literal_affine_rays_residue_and_eventual_polynomial_signs_no_target_property','period':L,'work_used':w.used}


def basis_reference(k,patterns,r,cap):
    """Independent prime-clause census by full ternary marginal counts.
    An impossible partial assignment is prime iff every single-coordinate
    deletion is possible. Separately verify exact model set and necessity.
    """
    w=Work(cap);size=3**k;w.spend(size);counts=[0]*size;pw=[3**i for i in range(k)]
    for m in patterns:
        cells=[0]
        for i in range(k):cells += [a+(2 if m>>i&1 else 1)*pw[i] for a in cells]
        w.spend(len(cells))
        for a in cells:counts[a]+=1
    prime=set()
    for a,n in enumerate(counts):
        if n:continue
        w.spend(k);digits=[a//p%3 for p in pw]
        if all(counts[a-v*pw[i]] for i,v in enumerate(digits) if v):
            prime.add((sum(1<<i for i,v in enumerate(digits) if v==2),sum(1<<i for i,v in enumerate(digits) if v==1)))
    cs=r['prime_clauses'];keys={(c['positive'],c['negative']) for c in cs};active=r['irredundant_basis'];selected=[cs[a['clause_index']] for a in active];hits=lambda m,c:(m&c['positive']==c['positive'] and not m&c['negative'])
    ok=keys==prime and len(keys)==len(cs) and all({i for i,_ in c['drop_witnesses']}=={i for i in range(k) if (c['positive']|c['negative'])>>i&1} and all(m in patterns and m&(c['positive']&~(1<<i))==c['positive']&~(1<<i) and not m&(c['negative']&~(1<<i)) for i,m in c['drop_witnesses']) for c in cs)
    w.spend((1<<k)*max(1,len(selected)))
    ok=ok and {m for m in range(1<<k) if not any(hits(m,c) for c in selected)}==patterns
    for i,a in enumerate(active):
        m=a['necessity_witness'];ok=ok and m not in patterns and 0<=m<1<<k and [j for j,c in enumerate(selected) if hits(m,c)]==[i]
    return ok,{'coverage':'complete_prime_clause_set_and_deletion_irredundant_basis_not_globally_shortest_basis','prime_clauses':len(prime),'retained_clauses':len(active),'work_used':w.used}


def concept_reference(patterns,target,features,r,cap):
    """Complete small-vocabulary DNF check with a forward exact cover DP.
    Optimize number of terms then literal count, not arbitrary expression size.
    """
    w=Work(cap);mask=sum(1<<i for i in features);pos={p for p in patterns if p>>target&1};neg=patterns-pos
    if r['status']=='REFUTED_OBSERVABLE_VOCABULARY':
        x,y=r['patterns'];return x in neg and y in pos and x&mask==y&mask,{'coverage':'concrete_vocabulary_collision','optimum_checked':False}
    terms=[tuple(a) for a in r['terms']];holds=lambda p,a,b:p&a==a and not p&b
    if any(a&b or (a|b)&~mask for a,b in terms):return False,{'coverage':'invalid DNF vocabulary','optimum_checked':False}
    w.spend(max(1,len(terms))*len(patterns));ok=all(any(holds(p,a,b) for a,b in terms)==(p in pos) for p in patterns)
    lits=sum((a|b).bit_count() for a,b in terms)
    if not ok or lits!=r['literal_count']:return False,{'coverage':'literal_DNF_semantics','optimum_checked':False}
    if r['status']!='OPTIMAL_DNF':return True,{'coverage':'literal_DNF_semantics_only_nonoptimal_claim','optimum_checked':False}
    positives=sorted(pos);cells={};primes=0;w.spend(3**len(features)*max(1,len(patterns)))
    for vs in product((-1,0,1),repeat=len(features)):
        a=sum(1<<i for i,v in zip(features,vs) if v==1);b=sum(1<<i for i,v in zip(features,vs) if v==0)
        if any(holds(p,a,b) for p in neg):continue
        covered=sum(1<<j for j,p in enumerate(positives) if holds(p,a,b))
        if not covered:continue
        if not all(any(holds(p,a&~(1<<i),b&~(1<<i)) for p in neg) for i,v in zip(features,vs) if v!=-1):continue
        primes+=1;n=(a|b).bit_count();cells[covered]=min(cells.get(covered,n),n)
    # Forward dynamic programming across prime terms; independent of the
    # native recursive branching on an uncovered positive model.
    dp={0:(0,0)};full=(1<<len(positives))-1
    for covered,n in cells.items():
        w.spend(len(dp));new=dict(dp)
        for a,(k,l) in dp.items():
            v=a|covered;c=(k+1,l+n)
            if c<new.get(v,(10**9,10**9)):new[v]=c
        dp=new
    return dp.get(full)==(len(terms),lits) and primes==r['prime_implicants'],{'coverage':'complete_optimal_DNF_within_declared_vocabulary','optimum_checked':True,'prime_implicants':primes,'cover_states':len(dp),'work_used':w.used}


def rooted_factor_reference(q,r,cap):
    w=Work(cap);m=q['a']+q['b']+2;fs=r['factorization'];ds={1};v=1;seen=set()
    for a in fs:
        p,e=a['prime'],a['exponent'];w.spend();
        if p in seen or e<1 or not lucas_order(p,a['certificate'],w):return False,{'coverage':'factorization failed'}
        seen.add(p);v*=p**e;w.spend(len(ds)*(e+1));ds={d*p**i for d in ds for i in range(e+1)}
    if v!=m or len(ds)!=r['divisor_count'] or r['m']!=m:return False,{'coverage':'factorization or divisor count mismatch'}
    test=t6_counts(m,ds);ok=(test(q['a']) or test(q['b']))==(r['status']=='ROOT_ZERO_EXISTS')
    if r['status']=='ROOT_ZERO_EXISTS':
        z=r['label'];d=z['divisor'];k=z['second_leaf_count'];x=m-d;mandatory=z['mandatory_cycle'];p=z['pairs'];f=z['fixed_point'];lo=z['paired_low'];hi=z['paired_high'];j=k+1-mandatory['count']
        ok=ok and d in ds and 1<=d<=m//2 and k in (q['a'],q['b']) and test(k) and z['center']==0 and z['hub_m']==m and z['hub_x']==x and mandatory=={'start':d,'step':d,'count':m//d-1} and j==2*p+int(f is not None) and 0<=j<=d-1 and p>=0 and lo=={'start':x+1,'count':p} and hi=={'start':m-p,'count':p} and (not p or x+p<m-p) and (f is None or 2*f==m+x and x+p<f<m-p)
        if m<=2048:
            w.spend(m);S={d*i for i in range(1,m//d)}|set(range(x+1,x+1+p))|set(range(m-p,m))
            if f is not None:S.add(f)
            A=set(range(1,m))-S;B=S-{x};edges=[m,x]+[m-a for a in A]+[abs(x-b) for b in B];ok=ok and sorted([len(A),len(B)])==sorted([q['a'],q['b']]) and sorted(edges)==list(range(1,m+1))
    if m<=16 and (m-1)*(2**(m-2)-2)*m<=cap-w.used:
        ps,n=actual_root_zero_counts(m);ok=ok and ((q['a'] in ps or q['b'] in ps)==(r['status']=='ROOT_ZERO_EXISTS'));return ok,{'coverage':'complete_small_labeling_reference','labelings':n}
    return ok,{'coverage':'certified_factorization_and_compressed_root_zero_label_conditional_on_T6_not_GTC','divisors':len(ds),'work_used':w.used}
