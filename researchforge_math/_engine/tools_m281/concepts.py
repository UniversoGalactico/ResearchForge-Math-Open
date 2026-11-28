"""Exact concept synthesis and prime-clause extraction from certified Boolean banks.
No observation-only corpus is silently promoted into a universal model.
An optimal DNF is minimal in number of terms within its declared vocabulary,
NOT a claim of globally shortest arbitrary mathematical expression.
"""
from collections import defaultdict
from tools_m225.common import digest
from . import boolean_divisibility as B, polynomial_modular as P
SCHEMA='rf.m281.concepts.v1'

def models(kind,q,r):
    if kind=='divisibility':
        _,atoms=B.parse(q);_,glob=B.recover(q,r,True)
    elif kind=='modular':atoms,glob=P.recover(q,r,True)
    elif kind in ('linear','affine','weighted'):
        from . import linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W
        m={'linear':L,'affine':A,'weighted':W}[kind]
        _,mins=m.recover(q,r);return len(q['atoms'] if kind=='weighted' else q['forms']),sorted(x['pattern'] for x in mins)
    else:raise ValueError('bank kind')
    return len(atoms),sorted(glob)

def bits(x):
    while x:
        b=x&-x;x-=b;yield b

def incidence(k,patterns):
    full=(1<<len(patterns))-1
    p=[sum(1<<i for i,x in enumerate(patterns) if x>>j&1) for j in range(k)]
    return full,p

def supports(full,inc,p,n):
    out=full
    for b in bits(p):out&=inc[b.bit_length()-1]
    for b in bits(n):out&=full^inc[b.bit_length()-1]
    return out

def cube_holds(m,p,n):return m&p==p and not m&n

def prime_obstructions(k,patterns):
    """All minimal inconsistent partial assignments (prime implicates as exclusions)."""
    full,inc=incidence(k,patterns);out=[];nodes=0
    def visit(i,p,n,support):
        nonlocal nodes
        nodes+=1
        if not support:
            drops=[]
            for b in bits(p|n):
                a=supports(full,inc,p&~b,n&~b)
                if not a:return
                drops.append([b.bit_length()-1,patterns[(a&-a).bit_length()-1]])
            out.append({'positive':p,'negative':n,'drop_witnesses':drops});return
        if i==k:return
        b=1<<i
        visit(i+1,p,n,support);visit(i+1,p|b,n,support&inc[i]);visit(i+1,p,n|b,support&(full^inc[i]))
    # A forbidden cube can occur repeatedly with different trailing absent variables.
    visit(0,0,0,full)
    unique={(c['positive'],c['negative']):c for c in out}
    return sorted(unique.values(),key=lambda c:((c['positive']|c['negative']).bit_count(),c['positive'],c['negative'])),nodes

def irredundant(k,patterns,clauses):
    ps=set(patterns);bad=[m for m in range(1<<k) if m not in ps]
    counts=[0]*len(bad);hits=[]
    for c in clauses:
        a=[i for i,m in enumerate(bad) if cube_holds(m,c['positive'],c['negative'])];hits.append(a)
        for i in a:counts[i]+=1
    if any(v==0 for v in counts):raise ArithmeticError('incomplete prime clause coverage')
    active=[]
    for j in reversed(range(len(clauses))):
        a=hits[j]
        if all(counts[i]>1 for i in a):
            for i in a:counts[i]-=1
        else:active.append(j)
    active.sort()
    return [{'clause_index':j,'necessity_witness':bad[next(i for i in hits[j] if counts[i]==1)]} for j in active]

def basis(kind,q,r):
    k,patterns=models(kind,q,r);clauses,nodes=prime_obstructions(k,patterns);small=irredundant(k,patterns,clauses)
    return {'schema':SCHEMA,'mode':'prime_clause_basis','kind':kind,'request_sha256':digest(q),'bank_sha256':digest(r),'atoms':k,'feasible_patterns':len(patterns),'prime_clauses':clauses,'irredundant_basis':small,'nodes':nodes}

def verify_basis(kind,q,r,out):
    """Independent semantics checks: exact model set, minimal dropped-literal witnesses,
    and a unique excluded assignment for each retained rule. Completeness of the list
    of ALL prime clauses is verified by a separate ternary traversal.
    """
    try:
        k,patterns=models(kind,q,r);ps=set(patterns);full,inc=incidence(k,patterns)
        if out['schema']!=SCHEMA or out['mode']!='prime_clause_basis' or out['kind']!=kind or out['request_sha256']!=digest(q) or out['bank_sha256']!=digest(r) or out['atoms']!=k or out['feasible_patterns']!=len(ps):return False
        cls=out['prime_clauses'];keys=set();masks=[]
        for c in cls:
            p,n=c['positive'],c['negative'];
            if any(type(x) is not int or not 0<=x<1<<k for x in (p,n)) or p&n or (p,n) in keys or supports(full,inc,p,n):return False
            keys.add((p,n));masks.append((p,n));ds=c['drop_witnesses']
            if [i for i,_ in ds]!=[b.bit_length()-1 for b in bits(p|n)]:return False
            if any(m not in ps or not cube_holds(m,p&~(1<<i),n&~(1<<i)) for i,m in ds):return False
        # Exhaust all ternary partial assignments for independent completeness.
        from itertools import product
        for vs in product((-1,0,1),repeat=k):
            p=sum(1<<i for i,v in enumerate(vs) if v==1);n=sum(1<<i for i,v in enumerate(vs) if v==0)
            if not supports(full,inc,p,n) and all(supports(full,inc,p&~b,n&~b) for b in bits(p|n)) and (p,n) not in keys:return False
        active=out['irredundant_basis'];ids=[c['clause_index'] for c in active]
        if len(set(ids))!=len(ids) or any(type(j) is not int or not 0<=j<len(cls) for j in ids):return False
        for m in range(1<<k):
            if (not any(cube_holds(m,*masks[j]) for j in ids))!=(m in ps):return False
        for a in active:
            j=a['clause_index'];m=a['necessity_witness']
            if type(m) is not int or not 0<=m<1<<k or m in ps or not cube_holds(m,*masks[j]) or any(cube_holds(m,*masks[i]) for i in ids if i!=j):return False
        return True
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False

def concept_inputs(k,target,features):
    if type(target) is not int or not 0<=target<k or type(features) is not list or any(type(j) is not int or not 0<=j<k or j==target for j in features) or len(set(features))!=len(features):raise ValueError('target/features')
    return sorted(features)

def projected(patterns,target,features):
    allow=sum(1<<i for i in features);groups={}
    for m in patterns:groups.setdefault(m&allow,{})[int(bool(m&(1<<target)))]=m
    collision=next((v for v in groups.values() if len(v)==2),None)
    return groups,collision

def implicants(k,patterns,target,features):
    full,inc=incidence(k,patterns);positive=inc[target];negative=full^positive;out={}
    def visit(i,p,n,s):
        if not s&positive:return
        if not s&negative:
            if any(not (supports(full,inc,p&~b,n&~b)&negative) for b in bits(p|n)):return
            out[p,n]=s;return
        if i==len(features):return
        j=features[i];b=1<<j
        visit(i+1,p,n,s);visit(i+1,p|b,n,s&inc[j]);visit(i+1,p,n|b,s&(full^inc[j]))
    visit(0,0,0,full)
    return [(p,n,s) for (p,n),s in sorted(out.items(),key=lambda x:((x[0][0]|x[0][1]).bit_count(),x[0]))],positive

def cover_minimum(terms,positive,cap=100000):
    """Exact memoized set cover; certificate is independently replayable. Optimize
    number of terms first, then literals. On cap, return only a valid greedy cover.
    """
    if type(cap) is not int or not 1<=cap<=1000000:raise ValueError('cover budget')
    if not positive:return [],0,True
    choices=defaultdict(list)
    for j,(_,_,s) in enumerate(terms):
        for b in bits(s):choices[b].append(j)
    if any(not choices[b] for b in bits(positive)):raise ArithmeticError('uncovered positive model')
    def cost(js):return len(js),sum((terms[j][0]|terms[j][1]).bit_count() for j in js),tuple(sorted(js))
    # Greedy upper bound is always valid; no optimality is claimed if capped.
    left=positive;greedy=[]
    while left:
        j=max(range(len(terms)),key=lambda j:((terms[j][2]&left).bit_count(),-(terms[j][0]|terms[j][1]).bit_count(),-j));greedy.append(j);left&=~terms[j][2]
    memo={0:[]};states=0
    class Budget(Exception):pass
    def dp(left):
        nonlocal states
        if left in memo:return memo[left]
        if states>=cap:raise Budget
        states+=1;b=min(bits(left),key=lambda b:len(choices[b]));best=None
        for j in choices[b]:
            v=[j,*dp(left&~terms[j][2])]
            if best is None or cost(v)<cost(best):best=v
        memo[left]=best;return best
    try:return sorted(dp(positive)),states,True
    except (Budget,RecursionError):return sorted(greedy),states,False

def synthesize(kind,q,r,target,features,cap=100000):
    k,patterns=models(kind,q,r);features=concept_inputs(k,target,features);groups,bad=projected(patterns,target,features)
    meta={'schema':SCHEMA,'mode':'concept','kind':kind,'request_sha256':digest(q),'bank_sha256':digest(r),'target':target,'features':features,'cap':cap}
    if bad:return {**meta,'status':'REFUTED_OBSERVABLE_VOCABULARY','patterns':[bad[0],bad[1]]}
    terms,pos=implicants(k,patterns,target,features);js,states,complete=cover_minimum(terms,pos,cap)
    return {**meta,'status':'OPTIMAL_DNF' if complete else 'EXACT_DNF_NONOPTIMAL','terms':[[terms[j][0],terms[j][1]] for j in js],'prime_implicants':len(terms),'states':states,'literal_count':sum((terms[j][0]|terms[j][1]).bit_count() for j in js)}

def verify_concept(kind,q,r,out):
    try:
        k,patterns=models(kind,q,r);t=out['target'];fs=concept_inputs(k,t,out['features']);allow=sum(1<<i for i in fs)
        if out['schema']!=SCHEMA or out['mode']!='concept' or out['kind']!=kind or out['request_sha256']!=digest(q) or out['bank_sha256']!=digest(r) or fs!=out['features']:return False
        if out['status']=='REFUTED_OBSERVABLE_VOCABULARY':
            a,b=out['patterns'];return a in patterns and b in patterns and a&allow==b&allow and not a&(1<<t) and bool(b&(1<<t))
        if out['status'] not in ('OPTIMAL_DNF','EXACT_DNF_NONOPTIMAL'):return False
        terms=out['terms'];seen=set()
        for p,n in terms:
            if any(type(x) is not int or x<0 or x&~allow for x in (p,n)) or p&n or (p,n) in seen:return False
            seen.add((p,n))
        if any(any(cube_holds(m,p,n) for p,n in terms)!=bool(m&(1<<t)) for m in patterns):return False
        if out['literal_count']!=sum((p|n).bit_count() for p,n in terms):return False
        if out['status']=='OPTIMAL_DNF':
            allterms,pos=implicants(k,patterns,t,fs);js,_,complete=cover_minimum(allterms,pos,out['cap'])
            return complete and len(terms)==len(js) and out['literal_count']==sum((allterms[j][0]|allterms[j][1]).bit_count() for j in js) and out['prime_implicants']==len(allterms)
        return True
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False
