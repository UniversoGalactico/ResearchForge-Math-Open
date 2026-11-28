"""Detect local/global gaps in exact monomial-divisibility banks and synthesize
minimum-modulus countermodels using fixed-exponent saturation + min-product DP.
All minimality claims are bounded by explicit, replayed certificates.
"""
from collections import Counter
from math import prod
from tools_m225.common import digest
from . import boolean_divisibility as B,crt
SCHEMA='rf.m281.prime_layers.v1'
MIN_SCHEMA='rf.m281.minimum_modulus.v1'

def gap_discovery(q,r,max_examples=100):
    d,atoms=B.parse(q);local,glob=B.recover(q,r,True);k=len(atoms)
    if type(max_examples) is not int or not 0<=max_examples<=10000:raise ValueError('example cap')
    patterns=sorted(glob);full=(1<<len(patterns))-1
    pos=[sum(1<<i for i,m in enumerate(patterns) if m>>j&1) for j in range(k)]
    local_mask=sum(1<<i for i,m in enumerate(patterns) if m in local)
    ranks={m:len(glob[m]) for m in patterns};rank_masks={a:sum(1<<i for i,m in enumerate(patterns) if ranks[m]==a) for a in sorted(set(ranks.values()))}
    counts=Counter();examples=[];minimum_prime_counts=Counter()
    for j in range(k):
        cols=[i for i in range(k) if i!=j]
        def visit(i,premise,p):
            if i==len(cols):
                for y in (0,1):
                    target=pos[j] if y else full^pos[j];bad=p&(full^target)
                    if not bad:continue
                    if bad&local_mask:counts['REFUTABLE_BY_PRIME_POWER']+=1;continue
                    kind='LOCAL_TRUE_GLOBAL_FALSE' if p&local_mask else 'LOCAL_VACUOUS_GLOBAL_FALSE'
                    counts[kind]+=1;rank=next(a for a,b in rank_masks.items() if bad&b);minimum_prime_counts[rank]+=1
                    if len(examples)<max_examples:
                        b=bad&rank_masks[rank];mask=patterns[(b&-b).bit_length()-1]
                        examples.append({'premise':premise[:],'target':[j,y],'kind':kind,'minimum_distinct_primes':rank,'counterpattern':mask})
                return
            c=cols[i];visit(i+1,premise,p);visit(i+1,premise+[[c,0]],p&(full^pos[c]));visit(i+1,premise+[[c,1]],p&pos[c])
        visit(0,[],full)
    return {'schema':SCHEMA,'request_sha256':digest(q),'bank_sha256':digest(r),'counts':dict(counts),'global_patterns_by_minimum_primes':dict(Counter(ranks.values())),
            'gap_laws_by_minimum_primes':dict(minimum_prime_counts),'max_examples':max_examples,'examples':examples}

def verify_gaps(q,r,report):
    try:return digest(gap_discovery(q,r,report['max_examples']))==digest(report)
    except (ValueError,TypeError,KeyError,IndexError):return False

def fixed(q,t,cap=1000000):
    """Complete local patterns for any prime with valuation of m fixed to t.
    Truncate each variable at the largest saturation threshold for that variable.
    """
    d,atoms=B.parse(q)
    if type(t) is not int or not 1<=t<=10**6 or type(cap) is not int or not 1<=cap<=10**7:raise ValueError('fixed exponent cap')
    bounds=[max(((a[-1]*t+a[j]-1)//a[j] for a in atoms if a[j]),default=0) for j in range(d)]
    sizes=[b+1 for b in bounds];size=prod(sizes);found={};n=0
    for vs in crt.grid(sizes):
        if n>=cap:break
        n+=1;v=[*vs,t];mask=B.local_pattern(atoms,v);found.setdefault(mask,v)
    return {'exponent':t,'bounds':bounds,'size':size,'examined':n,'complete':n==size,'patterns':[[m,v] for m,v in sorted(found.items())]}

def fixed_verify(q,r,cap=10**7):
    try:
        d,atoms=B.parse(q);t=r['exponent'];bounds=[max(((a[-1]*t+a[j]-1)//a[j] for a in atoms if a[j]),default=0) for j in range(d)]
        if type(t) is not int or not 1<=t<=10**6 or r['bounds']!=bounds or r['size']!=prod(b+1 for b in bounds) or type(r['examined']) is not int or not 0<=r['examined']<=r['size'] or r['complete']!=(r['examined']==r['size']):return False
        seen=set()
        for m,v in r['patterns']:
            if type(m) is not int or m in seen or type(v) is not list or len(v)!=d+1 or v[-1]!=t or any(type(x) is not int or not 0<=x<=b for x,b in zip(v[:-1],bounds)) or B.local_pattern(atoms,v)!=m:return False
            seen.add(m)
        if r['complete']:
            if r['size']>cap:return False
            # Independent scalar pass, use same saturation lemma but direct products.
            masks={B.local_pattern(atoms,[*vs,t]) for vs in crt.grid([b+1 for b in bounds])}
            return masks==seen
        return True
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False

def minimum_local_exponents(q,r,cap=1000000,max_exponent=10000):
    d,atoms=B.parse(q);local,glob=B.recover(q,r,True)
    if type(cap) is not int or not 1<=cap<=10**7 or type(max_exponent) is not int or not 1<=max_exponent<=10**6:raise ValueError('budget')
    seen={};layers=[];left=cap;top=min(max(v[-1] for v in local.values()),max_exponent)
    for t in range(1,top+1):
        if left<1:break
        layer=fixed(q,t,left);left-=layer['examined'];layers.append(layer)
        # A partial layer may contain new exact witnesses, but no later layer can
        # establish minimality of a pattern omitted here.
        for m,v in layer['patterns']:seen.setdefault(m,v)
        if not layer['complete'] or len(seen)==len(local):break
    complete=bool(layers) and all(x['complete'] for x in layers) and set(seen)==set(local)
    return {'status':'COMPLETE' if complete else 'PARTIAL','layers':layers,'minimum_valuations':[[m,v] for m,v in sorted(seen.items())], 'examined':cap-left,'cap':cap,'max_exponent':max_exponent}

def recover_layers(q,r,report,require_complete=True):
    d,atoms=B.parse(q);local,glob=B.recover(q,r,True)
    if report['status'] not in ('COMPLETE','PARTIAL') or (require_complete and report['status']!='COMPLETE'):raise ValueError('scope')
    seen={};left=10**7
    for t,layer in enumerate(report['layers'],1):
        if layer['exponent']!=t or not fixed_verify(q,layer,left):raise ValueError('layer')
        left-=layer['examined']
        for m,v in layer['patterns']:seen.setdefault(m,v)
    if report['minimum_valuations']!=[[m,v] for m,v in sorted(seen.items())]:raise ValueError('first occurrence')
    if report['status']=='COMPLETE' and (not all(x['complete'] for x in report['layers']) or set(seen)!=set(local)):raise ValueError('incomplete local minima')
    return seen

def min_products(q,mins,max_bits=12000,op_cap=10000000):
    d,atoms=B.parse(q);k=len(atoms);full=(1<<k)-1
    if type(max_bits) is not int or not 64<=max_bits<=12000 or type(op_cap) is not int or not 1<=op_cap<=100000000:raise ValueError('product budget')
    # Exact product comparisons; if a candidate exceeds max_bits, mark partial.
    # Prefix state (j,mask) stores smallest modulus using first j primes.
    best={};dp={full:(1,[])};operations=0;complete=True
    for j,p in enumerate(B.PRIMES[:k]):
        nxt={};powers={}
        for m,v in mins.items():
            t=v[-1]
            if t*(p.bit_length()-1)>max_bits:powers[m]=None;complete=False
            else:
                z=p**t;powers[m]=z if z.bit_length()<=max_bits else None
                if powers[m] is None:complete=False
        for mask,(cost,seq) in dp.items():
            for m,v in mins.items():
                if operations>=op_cap:complete=False;break
                operations+=1;h=mask&m
                if h==mask and j>0:continue
                if powers[m] is None:continue
                z=cost*powers[m]
                if z.bit_length()>max_bits:complete=False;continue
                if h not in nxt or z<nxt[h][0]:nxt[h]=(z,seq+[(p,m)])
            if operations>=op_cap:break
        if operations>=op_cap:complete=False
        for h,entry in nxt.items():
            if h not in best or entry[0]<best[h][0]:best[h]=entry
        dp=nxt
        if not dp or operations>=op_cap:break
    return best,operations,complete

def solve(q,r,cap=1000000,max_exponent=10000,max_bits=12000,op_cap=10000000):
    d,atoms=B.parse(q);layers=minimum_local_exponents(q,r,cap,max_exponent)
    meta={'schema':MIN_SCHEMA,'request_sha256':digest(q),'bank_sha256':digest(r),'layers':layers,'max_bits':max_bits,'op_cap':op_cap}
    if layers['status']!='COMPLETE':return {**meta,'status':'UNKNOWN_LOCAL_MINIMA'}
    mins=recover_layers(q,r,layers);best,ops,complete=min_products(q,mins,max_bits,op_cap)
    return {**meta,'status':'COMPLETE' if complete else 'PARTIAL_PRODUCTS','operations':ops,
            'minima':[{'pattern':m,'modulus':v,'factors':[{'prime':p,'valuations':mins[a]} for p,a in seq]} for m,(v,seq) in sorted(best.items())]}

def verify(q,r,report,require_complete=True):
    try:
        if report['schema']!=MIN_SCHEMA or report['request_sha256']!=digest(q) or report['bank_sha256']!=digest(r) or (require_complete and report['status']!='COMPLETE'):return False
        mins=recover_layers(q,r,report['layers'],True);best,ops,complete=min_products(q,mins,report['max_bits'],report['op_cap'])
        if report['status']!=('COMPLETE' if complete else 'PARTIAL_PRODUCTS'):return False
        expected=[{'pattern':m,'modulus':v,'factors':[{'prime':p,'valuations':mins[a]} for p,a in seq]} for m,(v,seq) in sorted(best.items())]
        if expected!=report['minima'] or ops!=report['operations']:return False
        return all(B.verify_witness(q,{'pattern':e['pattern'],'factors':e['factors']}) and prod(p['prime']**p['valuations'][-1] for p in e['factors'])==e['modulus'] for e in expected)
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False

def smallest_counterexample(q,r,report,formula):
    d,atoms=B.parse(q)
    if not verify(q,r,report,True):raise ValueError('minimum bank not verified')
    B.formula_eval(formula,0,len(atoms))
    bad=[e for e in report['minima'] if not B.formula_eval(formula,e['pattern'],len(atoms))]
    return {'status':'PROVED_UNIVERSAL_BOOLEAN_DIVISIBILITY'} if not bad else {'status':'MINIMUM_COUNTEREXAMPLE_MODULUS','witness':min(bad,key=lambda e:e['modulus'])}
