"""Exact Boolean theory of monomial divisibility with a shared arbitrary m>=2.
Local prime-valuation patterns are exact rational-polyhedral feasibility cells.
Global patterns are the nonempty meet-closure of local patterns (CRT not needed:
distinct primes realize local valuations independently). Zero inputs are covered
by finite saturation of their valuations for any fixed finite atom bank.
"""
from math import gcd,lcm
from collections import Counter
from time import monotonic
from tools_m277 import cuts
from tools_m225.common import digest
SCHEMA='rf.m281.boolean_divisibility.v1'
PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37)

def parse(q):
    if type(q) is not dict or set(q)!={'variables','atoms'}:raise ValueError('bank fields')
    d=q['variables'];atoms=q['atoms']
    if type(d) is not int or not 1<=d<=10 or type(atoms) is not list or not 1<=len(atoms)<=12:raise ValueError('bank dimensions')
    for a in atoms:
        if type(a) is not list or len(a)!=d+1 or any(type(x) is not int or not 0<=x<=10000 for x in a) or a[-1]<1:raise ValueError('monomial row')
    return d,atoms

def rows_for(d,atoms,prefix):
    n=len(prefix);base=[[*[int(i==j) for j in range(d+1)],int(i==d)] for i in range(d+1)]
    for a,y in zip(atoms[:n],prefix):
        row=a[:-1]+[-a[-1]]
        base.append(row+[0] if y==1 else [-x for x in row]+[1])
    return base

def local_pattern(atoms,v):return sum(1<<j for j,a in enumerate(atoms) if sum(x*y for x,y in zip(a[:-1],v[:-1]))>=a[-1]*v[-1])

def local_solve(rows,d,seconds,pivots):
    status,v=cuts.relaxation(d+1,rows,seconds,pivots)
    if status=='INFEASIBLE':
        w=[0]*len(rows)
        for i,weight in v:w[i]=weight
        return 'UNSAT',w
    if status=='FEASIBLE':
        den=lcm(*(a.denominator for a in v),1);vs=[int(a*den) for a in v];g=gcd(*vs)
        if g>1:vs=[x//g for x in vs]
        return 'SAT',vs
    return 'UNKNOWN',None

def local_verify(rows,d,status,v):
    if type(v) is not list or any(type(x) is not int or x<0 or x.bit_length()>4096 for x in v):return False
    if status=='SAT':return len(v)==d+1 and all(cuts.holds(row,v) for row in rows)
    if status=='UNSAT':return len(v)==len(rows) and all(sum(w*row[j] for w,row in zip(v,rows))==0 for j in range(d+1)) and sum(w*row[-1] for w,row in zip(v,rows))>0
    return False

def closure(local,k):
    """Map global pattern -> a nonempty list of local patterns realizing it.
    Each new AND can only delete bits, so <=k+1 factors are sufficient.
    For compact witnesses retain shorter factor lists when they are found.
    """
    result={}
    for p in sorted(local):
        prev=list(result.items());result[p]=[p]
        for g,ws in prev:
            h=g&p;w=ws+[p]
            if h not in result or len(w)<len(result[h]):result[h]=w
    return result

def solve(q,seconds=60,pivots=1024,max_nodes=8191):
    d,atoms=parse(q);k=len(atoms)
    if type(seconds) not in (int,float) or not 0<seconds<=120 or type(pivots) is not int or not 1<=pivots<=2048 or type(max_nodes) is not int or not 1<=max_nodes<=8191:raise ValueError('budget')
    meta={'schema':SCHEMA,'request_sha256':digest(q)};deadline=monotonic()+seconds;entries=[];local={};nodes=0;unknown=False
    # Check full patterns first, pruning infeasible prefixes. One exact LP per node.
    # A parent SAT witness supplies a free SAT certificate to one child.
    def visit(prefix,inherited=None):
        nonlocal nodes,unknown
        if nodes>=max_nodes or monotonic()>=deadline:unknown=True;return
        rows=rows_for(d,atoms,prefix);nodes+=1
        if inherited is not None and local_verify(rows,d,'SAT',inherited):status,v='SAT',inherited
        else:status,v=local_solve(rows,d,max(0,deadline-monotonic()),pivots)
        if status=='UNKNOWN':unknown=True;return
        if not local_verify(rows,d,status,v):raise ArithmeticError('local valuation certificate')
        if status=='UNSAT':entries.append({'prefix':prefix,'status':status,'certificate':v});return
        if len(prefix)==k:
            mask=local_pattern(atoms,v);local[mask]=v;entries.append({'prefix':prefix,'status':status,'certificate':v});return
        bit=(local_pattern(atoms,v)>>len(prefix))&1
        visit(prefix+[bit],v);visit(prefix+[1-bit])
    visit([])
    glob=closure(local,k)
    return {**meta,'status':'COMPLETE' if not unknown else 'PARTIAL','local_count':len(local),'global_count':len(glob),'nodes':nodes,
            'entries':entries,'global_patterns':sorted(glob),'local_patterns':sorted(local)}

def recover(q,r,require_complete=True):
    """Independent certificate replay; verifies prefix partition and exact closure."""
    d,atoms=parse(q);k=len(atoms)
    if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['status'] not in ('COMPLETE','PARTIAL') or (require_complete and r['status']!='COMPLETE'):raise ValueError('report scope')
    if type(r['entries']) is not list or len(r['entries'])>8192:raise ValueError('entries')
    visited=set();covered=set();local={}
    for e in r['entries']:
        p=e['prefix'];status=e['status'];v=e['certificate']
        if type(p) is not list or len(p)>k or any(type(y) is not int or y not in (0,1) for y in p) or not local_verify(rows_for(d,atoms,p),d,status,v):raise ValueError('invalid local certificate')
        pt=tuple(p)
        if pt in visited:raise ValueError('duplicate prefix')
        visited.add(pt)
        if status=='SAT':
            if len(p)!=k:raise ValueError('SAT prefix not a leaf')
            mask=local_pattern(atoms,v);local[mask]=v;covered.add(mask)
        else:
            a=sum(y<<i for i,y in enumerate(p))
            for rest in range(1<<(k-len(p))):covered.add(a|(rest<<len(p)))
    if r['status']=='COMPLETE' and len(covered)!=1<<k:raise ValueError('incomplete partition')
    # Reject overlap of SAT and UNSAT (impossible with sound certs), or extra prefixes.
    for p in visited:
        if any(p[:i] in visited for i in range(len(p))):raise ValueError('overlapping prefixes')
    glob=closure(local,k)
    if r['local_count']!=len(local) or r['global_count']!=len(glob) or r['local_patterns']!=sorted(local) or r['global_patterns']!=sorted(glob):raise ValueError('closure mismatch')
    return local,glob

def verify(q,r,require_complete=True):
    try:recover(q,r,require_complete);return True
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False

def pattern_witness(q,r,pattern):
    d,atoms=parse(q);local,glob=recover(q,r,False)
    if type(pattern) is not int or pattern not in glob:return None
    parts=glob[pattern]
    # Remove redundant factors until each remaining one is indispensable.
    i=0
    while len(parts)>1 and i<len(parts):
        t=parts[:i]+parts[i+1:];z=(1<<len(atoms))-1
        for p in t:z&=p
        if z==pattern:parts=t
        else:i+=1
    if len(parts)>len(PRIMES):raise ArithmeticError('meet witness bound')
    return {'pattern':pattern,'factors':[{'prime':p,'valuations':local[m]} for p,m in zip(PRIMES,parts)]}

def verify_witness(q,w):
    try:
        d,atoms=parse(q);p=w['pattern'];fs=w['factors']
        if type(p) is not int or not 0<=p<1<<len(atoms) or type(fs) is not list or not 1<=len(fs)<=len(PRIMES):return False
        mask=(1<<len(atoms))-1;pr=set()
        for part in fs:
            prime=part['prime'];v=part['valuations']
            if type(prime) is not int or prime not in PRIMES or prime in pr or type(v) is not list or len(v)!=d+1 or any(type(x) is not int or x<0 or x.bit_length()>4096 for x in v) or v[-1]<1:return False
            pr.add(prime);mask&=local_pattern(atoms,v)
        return mask==p
    except (ValueError,TypeError,KeyError,IndexError):return False

def formula_eval(f,mask,k,depth=0):
    if depth>32:raise ValueError('formula depth')
    if type(f) is int and 0<=f<k:return bool(mask>>f&1)
    if type(f) is bool:return f
    if type(f) is not list or not f:raise ValueError('formula')
    op=f[0];xs=f[1:]
    if op=='not' and len(xs)==1:return not formula_eval(xs[0],mask,k,depth+1)
    if op in ('and','or') and 1<=len(xs)<=32:
        vs=[formula_eval(x,mask,k,depth+1) for x in xs];return all(vs) if op=='and' else any(vs)
    if op in ('implies','iff','xor') and len(xs)==2:
        a,b=[formula_eval(x,mask,k,depth+1) for x in xs];return (not a or b) if op=='implies' else a==b if op=='iff' else a!=b
    raise ValueError('formula operator')

def decide(q,r,formula):
    d,atoms=parse(q);local,glob=recover(q,r,False);k=len(atoms);formula_eval(formula,0,k)
    bad=next((m for m in sorted(glob) if not formula_eval(formula,m,k)),None)
    if bad is not None:return {'status':'REFUTED_UNIVERSAL_BOOLEAN_DIVISIBILITY','witness':pattern_witness(q,r,bad)}
    if r['status']=='COMPLETE':return {'status':'PROVED_UNIVERSAL_BOOLEAN_DIVISIBILITY','patterns_checked':len(glob)}
    return {'status':'UNKNOWN_INCOMPLETE_BANK'}

def classify_implications(k,patterns,max_laws=10000):
    """Exact classifications on an already established finite truth-pattern set."""
    if type(k) is not int or not 1<=k<=12 or any(type(p) is not int or not 0<=p<1<<k for p in patterns):raise ValueError('patterns')
    if type(max_laws) is not int or not 0<=max_laws<=100000:raise ValueError('law cap')
    patterns=sorted(set(patterns));full=(1<<len(patterns))-1
    pos=[sum(1<<i for i,m in enumerate(patterns) if m>>j&1) for j in range(k)]
    counts=Counter();minimal=[];minimal_count=0;examples=[]
    for j in range(k):
        cols=[i for i in range(k) if i!=j];terms=[(i,y,pos[i] if y else full^pos[i]) for i in cols for y in (0,1)]
        def visit(i,premise,p):
            nonlocal minimal_count
            if i==len(cols):
                for y in (0,1):
                    target=pos[j] if y else full^pos[j];bad=p&(full^target)
                    if not p:counts['VACUOUS']+=1
                    elif bad:
                        counts['REFUTED']+=1
                        if len(examples)<100:examples.append({'premise':[[a,b] for a,b,_ in premise],'target':[j,y],'counterpattern':patterns[(bad&-bad).bit_length()-1]})
                    else:
                        counts['PROVED_NONVACUOUS']+=1
                        # Check deletion-minimality exactly in the full global model.
                        good=True
                        for h in range(len(premise)):
                            z=full
                            for t,(_,_,v) in enumerate(premise):
                                if t!=h:z&=v
                            if not z&(full^target):good=False;break
                        if good:
                            minimal_count+=1
                            if len(minimal)<max_laws:minimal.append({'premise':[[a,b] for a,b,_ in premise],'target':[j,y],'support_patterns':p.bit_count()})
                return
            visit(i+1,premise,p)
            for term in terms[2*i:2*i+2]:visit(i+1,premise+[term],p&term[2])
        visit(0,[],full)
    return {'candidate_count':2*k*3**(k-1),'counts':dict(counts),
            'minimal_count':minimal_count,'stored_minimal':minimal,'refutation_examples':examples,'max_laws':max_laws}


def discover(q,r,max_laws=10000):
    """Classify all 2*k*3^(k-1) literal conjunction-to-literal candidates."""
    d,atoms=parse(q);local,glob=recover(q,r,True)
    return {'schema':'rf.m281.boolean_discovery.v1','request_sha256':digest(q),'bank_sha256':digest(r),**classify_implications(len(atoms),glob,max_laws)}

def verify_discovery(q,r,report):
    try:return discover(q,r,report['max_laws'])==report
    except (ValueError,TypeError,KeyError,IndexError):return False
