"""Exact truth-pattern banks for arbitrary sparse integer polynomial congruences.
Prime-power splitting, variable components, exact valuation reduction for
monomial divisibility, and constructive CRT witnesses. Incomplete search is
never a proof. All limits are explicit and every certificate is replayable.
"""
from math import gcd,prod
from collections import defaultdict
from tools_m225.common import digest
from . import crt,boolean_divisibility as B
SCHEMA='rf.m281.polynomial_modular.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'variables','atoms'}:raise ValueError('fields')
    d=q['variables'];raw=q['atoms']
    if type(d) is not int or not 1<=d<=12 or type(raw) is not list or not 1<=len(raw)<=12:raise ValueError('dimensions')
    atoms=[]
    for a in raw:
        if type(a) is not dict or set(a)!={'terms','modulus','residue'}:raise ValueError('atom fields')
        m=a['modulus'];r=a['residue'];terms=a['terms']
        if type(m) is not int or not 2<=m<=10**9 or type(r) is not int or not 0<=r<m or type(terms) is not list or len(terms)>128:raise ValueError('atom bounds')
        ps=defaultdict(int)
        for c,e in terms:
            if type(c) is not int or c.bit_length()>256 or type(e) is not list or len(e)!=d or any(type(x) is not int or not 0<=x<=16 for x in e) or sum(e)>16:raise ValueError('monomial')
            ps[tuple(e)]+=c
        ps[(0,)*d]-=r
        atoms.append((m,tuple((c%m,e) for e,c in sorted(ps.items()) if c%m)))
    return d,atoms

def split_atoms(atoms):
    byp=defaultdict(list)
    for i,(m,terms) in enumerate(atoms):
        for p,q in crt.factor(m).items():
            ts=tuple((c%q,e) for c,e in terms if c%q)
            vs={j for _,e in ts for j,k in enumerate(e) if k}
            byp[p].append((i,q,ts,vs))
    return byp

def groups(atoms):
    out=[]
    for p,ls in sorted(split_atoms(atoms).items()):
        gs=[]
        for a in ls:
            vs=set(a[3]);xs=[a]
            hit=[i for i,(s,_) in enumerate(gs) if vs&s]
            for i in reversed(hit):s,z=gs.pop(i);vs|=s;xs+=z
            gs.append((vs,xs))
        for vs,xs in gs:
            vs=sorted(vs);xs=sorted(xs,key=lambda a:a[0]);rs=[max(a[1] for a in xs if j in a[3]) for j in vs]
            out.append((p,vs,rs,xs))
    return out

def vp(n,p):
    e=0
    while n%p==0 and n:n//=p;e+=1
    return e

def exponent(q,p):
    e=0
    while q>1:q//=p;e+=1
    return e

def can_valuation(xs):return all(len(ts)<=1 for _,_,ts,_ in xs)

def holds(terms,m,row):
    return sum(c*prod(pow(x,e,m) for x,e in zip(row,es) if e) for c,es in terms)%m==0

def local_mask(xs,row,k):
    mask=(1<<k)-1
    for i,m,ts,_ in xs:
        if not holds(ts,m,row):mask^=1<<i
    return mask

def enumerate_group(g,d,k,cap,*,scalar=False):
    p,vs,rs,xs=g;mode='VALUATION' if can_valuation(xs) else 'GRID';domains=[exponent(r,p)+1 for r in rs] if mode=='VALUATION' else rs
    size=prod(domains);found={};n=0;row=[0]*d
    # Scalar replay uses original modular polynomials, even in valuation mode.
    for ds in crt.grid(domains):
        if n>=cap:break
        n+=1
        if mode=='VALUATION':
            vals=[0 if v==exponent(r,p) else p**v for v,r in zip(ds,rs)]
        else:vals=list(ds)
        for j,v in zip(vs,vals):row[j]=v
        if mode=='VALUATION' and not scalar:
            vv=dict(zip(vs,ds));mask=(1<<k)-1
            for i,m,ts,_ in xs:
                if ts:
                    c,es=ts[0];v=vp(c,p)+sum(e*vv[j] for j,e in enumerate(es) if e)
                    if v<exponent(m,p):mask^=1<<i
        else:mask=local_mask(xs,row,k)
        found.setdefault(mask,vals)
    return {'prime':p,'variables':vs,'ranges':rs,'atoms':[a[0] for a in xs],'method':mode,'size':size,'examined':n,'complete':n==size,'patterns':[[m,v] for m,v in sorted(found.items())]}

def combine(parts,k,cap):
    result={(1<<k)-1:[]};operations=0;complete=True
    for part in parts:
        nxt={};required=len(result)*len(part['patterns'])
        if required>cap-operations:complete=False
        for a,path in result.items():
            for m,_ in part['patterns']:
                if operations>=cap:break
                operations+=1;nxt.setdefault(a&m,path+[m])
            if operations>=cap:break
        result=nxt
        if not result:break
    if parts and result and len(next(iter(result.values())))!=len(parts):return {},operations,False
    return result,operations,complete

def solve(q,cap=1000000,combine_cap=5000000):
    d,atoms=parse(q);k=len(atoms)
    if type(cap) is not int or not 1<=cap<=10**7 or type(combine_cap) is not int or not 1<=combine_cap<=10**8:raise ValueError('budget')
    spec=groups(atoms);parts=[];left=cap
    # Each component gets at least one representative if the global budget allows.
    for i,g in enumerate(spec):
        remaining=len(spec)-i-1;r=enumerate_group(g,d,k,max(0,left-remaining));left-=r['examined'];parts.append(r)
    glob,ops,complete=combine(parts,k,combine_cap)
    complete=complete and all(p['complete'] for p in parts)
    return {'schema':SCHEMA,'request_sha256':digest(q),'status':'COMPLETE' if complete else 'PARTIAL','parts':parts,'global_patterns':sorted(glob),'cap':cap,'combine_cap':combine_cap,'examined':cap-left,'combine_operations':ops}

def recover(q,r,require_complete=True,replay_cap=10**7):
    d,atoms=parse(q);k=len(atoms);spec=groups(atoms)
    if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status'] not in ('COMPLETE','PARTIAL') or (require_complete and r['status']!='COMPLETE') or len(r['parts'])!=len(spec):raise ValueError('scope')
    left=replay_cap;parts=[]
    for g,part in zip(spec,r['parts']):
        p,vs,rs,xs=g
        if part['prime']!=p or part['variables']!=vs or part['ranges']!=rs or part['atoms']!=[a[0] for a in xs] or part['method']!=('VALUATION' if can_valuation(xs) else 'GRID') or type(part['complete']) is not bool:raise ValueError('component shape')
        domains=[exponent(v,p)+1 for v in rs] if can_valuation(xs) else rs
        size=prod(domains)
        if type(part['examined']) is not int or part['size']!=size or not 0<=part['examined']<=size or part['complete']!=(part['examined']==size):raise ValueError('component counters')
        seen=set();row=[0]*d
        for m,vals in part['patterns']:
            if type(m) is not int or not 0<=m<1<<k or m in seen or type(vals) is not list or len(vals)!=len(vs) or any(type(v) is not int or not 0<=v<R for v,R in zip(vals,rs)):raise ValueError('bad witness')
            seen.add(m)
            for j,v in zip(vs,vals):row[j]=v
            if local_mask(xs,row,k)!=m:raise ValueError('wrong local witness')
        if part['complete']:
            replay=enumerate_group(g,d,k,left,scalar=True);left-=replay['examined']
            if not replay['complete'] or seen!={m for m,_ in replay['patterns']}:raise ValueError('local proof mismatch or verification budget')
        parts.append(part)
    cc=r['combine_cap']
    if type(cc) is not int or not 1<=cc<=10**8:raise ValueError('combine cap')
    glob,ops,complete=combine(parts,k,cc)
    if sorted(glob)!=r['global_patterns'] or (r['status']=='COMPLETE' and not (complete and all(p['complete'] for p in parts))):raise ValueError('global proof mismatch')
    return atoms,glob

def verify(q,r,require_complete=True,replay_cap=10**7):
    try:recover(q,r,require_complete,replay_cap);return True
    except (ValueError,TypeError,IndexError,KeyError,OverflowError):return False

def witness(q,r,mask):
    d,atoms=parse(q);_,glob=recover(q,r,False)
    if mask not in glob:return None
    accum=[(0,1)]*d
    for part,m in zip(r['parts'],glob[mask]):
        vals=dict(part['patterns'])[m]
        for j,mod,v in zip(part['variables'],part['ranges'],vals):
            a,b=accum[j]
            if gcd(b,mod)!=1:raise ArithmeticError('CRT overlap')
            accum[j]=(a+b*((v-a)*pow(b,-1,mod)%mod),b*mod)
    row=[a if a<=b//2 else a-b for a,b in accum]
    if not verify_witness(q,mask,row):raise ArithmeticError('CRT witness mismatch')
    return row

def verify_witness(q,mask,row):
    try:
        d,atoms=parse(q)
        return type(mask) is int and 0<=mask<1<<len(atoms) and type(row) is list and len(row)==d and all(type(x) is int and x.bit_length()<=4096 for x in row) and mask==sum(1<<i for i,(m,ts) in enumerate(atoms) if holds(ts,m,row))
    except (TypeError,ValueError,IndexError,KeyError):return False

def decide(q,r,formula):
    atoms,glob=recover(q,r,False);k=len(atoms);B.formula_eval(formula,0,k)
    bad=next((m for m in sorted(glob) if not B.formula_eval(formula,m,k)),None)
    if bad is not None:return {'status':'REFUTED_UNIVERSAL_MODULAR_FORMULA','pattern':bad,'witness':witness(q,r,bad)}
    return {'status':'PROVED_UNIVERSAL_MODULAR_FORMULA','patterns_checked':len(glob)} if r['status']=='COMPLETE' else {'status':'UNKNOWN_INCOMPLETE_BANK'}

def discover(q,r,max_laws=10000):
    atoms,glob=recover(q,r,True)
    return {'schema':'rf.m281.modular_discovery.v1','request_sha256':digest(q),'bank_sha256':digest(r),**B.classify_implications(len(atoms),glob,max_laws)}
