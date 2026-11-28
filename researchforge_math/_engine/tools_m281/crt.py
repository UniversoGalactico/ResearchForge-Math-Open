"""Exact modular sequents by coprime factor and variable-component decomposition.
No external dependencies. Incomplete searches never imply impossibility.
"""
from functools import lru_cache
from math import gcd, lcm
from collections import defaultdict
import rf_m280_periodic as old
import rf_m280 as M

def grid(sizes):
    """Lazy odometer; unlike itertools.product it never pools huge ranges."""
    if any(n<=0 for n in sizes):return
    ds=[0]*len(sizes)
    while True:
        yield tuple(ds)
        i=len(ds)-1
        while i>=0:
            ds[i]+=1
            if ds[i]<sizes[i]:break
            ds[i]=0;i-=1
        if i<0:return

@lru_cache(maxsize=4096)
def factor(n):
    if not 2 <= n <= 10**9: raise ValueError('modulus outside supported factorization budget')
    out={}; p=2
    while p*p<=n:
        if n%p==0:
            q=1
            while n%p==0: q*=p;n//=p
            out[p]=q
        p=3 if p==2 else p+2
    if n>1: out[n]=n
    return out

def split(g):
    e,k,m,r=g
    return {p:(e,k,q,r%q) for p,q in factor(m).items()}

def coords(g):return tuple(sorted(set(g[0][1:])))

def components(atoms):
    groups=[]
    for g in atoms:
        ids=set(coords(g)); hits=[i for i,(v,_) in enumerate(groups) if ids&v]
        gs=[g]
        for i in reversed(hits):
            v,ag=groups.pop(i);ids|=v;gs+=ag
        groups.append((ids,gs))
    return sorted(groups,key=lambda x:min(x[0]))

def setup(guards,target):
    if type(guards) not in (list,tuple) or len(guards)>64:raise ValueError('guard budget')
    t=old.atom(target);gs=tuple(old.atom(g) for g in guards)
    pp=defaultdict(list)
    for g in gs:
        for p,a in split(g).items():pp[p].append(a)
    ts=split(t);out=[]
    for p in sorted(set(pp)|set(ts)):
        local=pp[p]; goal=ts.get(p)
        for ids,ag in components(local+([goal] if goal else [])):
            tg=goal if goal is not None and set(coords(goal))<=ids else None
            # Remove the appended occurrence only; preserve any identical premise.
            if tg is not None: ag=list(ag);ag.remove(tg)
            vs=sorted(ids); ranges=[max(g[2] for g in ag+([tg] if tg else []) if i in coords(g)) for i in vs]
            out.append((p,vs,ranges,ag,tg))
    return gs,t,out

def value(g,row):return M.holds(g,row)

def search(vs,rs,gs,t,cap,*,scalar=False):
    """Find premise assignments of both truth values, or prove their absence.
    Fast search prunes only fully assigned violated guards. Scalar replay uses full grids.
    cap counts nodes (fast) or complete assignments (scalar)."""
    witnesses={}; nodes=0; exhausted=True
    goal={0,1} if t is not None else {1}
    row=[0]*(max(vs)+1)
    def record():
        y=int(value(t,row)) if t else 1
        if y not in witnesses:witnesses[y]=[row[i] for i in vs]
    if scalar:
        for ds in grid(rs):
            if nodes>=cap:exhausted=False;break
            nodes+=1
            for i,x in zip(vs,ds):row[i]=x
            if all(value(g,row) for g in gs):record()
            if witnesses.keys()>=goal:break
        else:exhausted=True
        if witnesses.keys()>=goal:exhausted=False
    else:
        # smaller domains and high constraint degree first; close each guard exactly once
        order=sorted(range(len(vs)),key=lambda j:(rs[j],-sum(vs[j] in coords(g) for g in gs),vs[j]))
        pos={vs[j]:k for k,j in enumerate(order)}
        checks=[[] for _ in order]
        for g in gs:checks[max(pos[i] for i in coords(g))].append(g)
        def dfs(k):
            nonlocal nodes,exhausted
            if k==len(order):record();return
            j=order[k];i=vs[j]
            for x in range(rs[j]):
                if nodes>=cap:exhausted=False;return
                nodes+=1;row[i]=x
                if all(value(g,row) for g in checks[k]):dfs(k+1)
                if witnesses.keys()>=goal or not exhausted:return
        dfs(0)
        if witnesses.keys()>=goal:exhausted=False
    possible={str(y):('SAT' if y in witnesses else 'UNSAT' if exhausted else 'UNKNOWN') for y in sorted(goal)}
    return {'possible':possible,'witnesses':{str(k):v for k,v in witnesses.items()},'nodes':nodes,'exhausted':exhausted}

def join(parts,selection):
    """Each variable appears at most once for each prime; combine via CRT."""
    accum={}
    for part,y in zip(parts,selection):
        ds=part['witnesses'][str(y)]
        for i,r,b in zip(part['variables'],part['ranges'],ds):
            a,m=accum.get(i,(0,1))
            assert gcd(m,r)==1
            a+=m*((b-a)*pow(m,-1,r)%r);m*=r
            accum[i]=(a,m)
    return {str(i):a if a<=m//2 else a-m for i,(a,m) in sorted(accum.items())}

def evaluate_witness(gs,t,y,w):
    ids={i for g in (*gs,t) for i in coords(g)}
    if not isinstance(w,dict) or set(w)!=set(map(str,ids)) or any(type(x) is not int for x in w.values()):return False
    row=[0]*(max(ids)+1)
    for i in ids:row[i]=w[str(i)]
    return all(value(g,row) for g in gs) and value(t,row)==bool(y)

def classify(parts,y):
    # For each component its premise is satisfiable iff any local outcome is SAT.
    # Global premise is a Cartesian product. Target is conjunction of target components.
    avail=[p['possible'] for p in parts]
    if any(all(v=='UNSAT' for v in a.values()) for a in avail):return 'PROVED_VACUOUS_SEQUENT',None,None
    any_sat=[next((int(k) for k,v in a.items() if v=='SAT'),None) for a in avail]
    if y==1:
        bad=next((i for i,a in enumerate(avail) if a.get('0')=='SAT'),None)
        if bad is not None and None not in any_sat:
            select=any_sat.copy();select[bad]=0
            return 'REFUTED_INTEGER_SEQUENT',join(parts,select),None
        if all(a.get('0','UNSAT')=='UNSAT' for a in avail):
            return ('PROVED_PERIODIC_SEQUENT' if None not in any_sat else 'PROVED_PREMISE_UNKNOWN'),None,join(parts,any_sat) if None not in any_sat else None
    else:
        if all(a.get('1')=='SAT' for a in avail):return 'REFUTED_INTEGER_SEQUENT',join(parts,[1]*len(parts)),None
        if any(a.get('1')=='UNSAT' for a in avail):
            return ('PROVED_PERIODIC_SEQUENT' if None not in any_sat else 'PROVED_PREMISE_UNKNOWN'),None,join(parts,any_sat) if None not in any_sat else None
    return 'UNKNOWN_BUDGET',None,None

def check(guards,target,y,cap=100000,*,scalar=False):
    if type(y) is not int or y not in (0,1) or type(cap) is not int or not 1<=cap<=10**7:raise ValueError('bad truth or cap')
    try:gs,t,spec=setup(guards,target)
    except (ValueError,TypeError,IndexError):return {'status':'UNSUPPORTED'}
    # Fixed global budget shared across factors. Every unknown is conservative.
    parts=[];remaining=cap
    for p,vs,rs,ag,tg in spec:
        r=search(vs,rs,ag,tg,remaining,scalar=scalar)
        remaining-=r['nodes']
        parts.append({'prime':p,'variables':vs,'ranges':rs,'has_target':tg is not None,**r})
    status,w,sat=classify(parts,y)
    if w is not None:assert evaluate_witness(gs,t,1-y,w)
    if sat is not None:assert evaluate_witness(gs,t,y,sat)
    return {'schema':'rf.m281.crt.v1','status':status,'witness':w,'premise_witness':sat,'components':parts,'nodes':cap-remaining,'cap':cap,
            'old_grid':lcm(*(g[2] for g in (*gs,t)))**len({i for g in (*gs,t) for i in coords(g)})}

def verify(guards,target,y,report,cap=1000000):
    """Independent grid replay of the local truth claims. Unknowns are not certified.
    Witnesses checked directly against original integer sequent. No trust in report counters.
    """
    try:
        if type(y) is not int or y not in (0,1):return False
        gs,t,spec=setup(guards,target)
        status=report['status']
        if status=='REFUTED_INTEGER_SEQUENT':return evaluate_witness(gs,t,1-y,report['witness'])
        if status not in ('PROVED_PERIODIC_SEQUENT','PROVED_VACUOUS_SEQUENT','PROVED_PREMISE_UNKNOWN'):return False
        replay=check(gs,t,y,cap,scalar=True)
        if status=='PROVED_VACUOUS_SEQUENT':return replay['status']==status
        if replay['status'] not in ('PROVED_PERIODIC_SEQUENT','PROVED_VACUOUS_SEQUENT','PROVED_PREMISE_UNKNOWN'):return False
        if status=='PROVED_PERIODIC_SEQUENT':return evaluate_witness(gs,t,y,report['premise_witness'])
        return True
    except (ValueError,TypeError,IndexError,KeyError,AssertionError):return False

def minimize(guards,target,y,cap=100000,limit=32):
    """Deletion-minimal relative to exact successful checks, never infer minimality from unknown."""
    gs=list(guards);r=check(gs,target,y,cap)
    if r['status']!='PROVED_PERIODIC_SEQUENT':return {'status':'NOT_NONVACUOUS_PROOF','result':r}
    attempts=0;unknown=0;i=0
    while i<len(gs) and attempts<limit:
        trial=gs[:i]+gs[i+1:];q=check(trial,target,y,cap);attempts+=1
        if q['status']=='PROVED_PERIODIC_SEQUENT':gs=trial;r=q
        else:
            unknown+=q['status']!='REFUTED_INTEGER_SEQUENT';i+=1
    return {'status':'DELETION_MINIMAL' if i==len(gs) and unknown==0 else 'REDUCED_NOT_CERTIFIED_MINIMAL','guards':gs,'removed':len(guards)-len(gs),'attempts':attempts,'unknown':unknown,'result':r}
