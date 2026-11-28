"""Counterexample depth measured by exact smallest modulus and minimal number
of distinct prime factors, not heuristic 'difficulty scores'. A stricter
premise is retained only if every single-literal deletion reduces the measured
threshold. Entire candidate banks are processed as bitsets, not stored.
"""
from collections import Counter
from heapq import heappush,heapreplace
from tools_m225.common import digest
from . import boolean_divisibility as B,prime_layers as PL,linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W
SCHEMA='rf.m281.ranked_discovery.v1'

def min_prime_ranks(local,k):
    # Each listed prime can contribute at most one local pattern. A skipped
    # factor is allowed; keep nonempty products only.
    best={}
    for p,ms in local:
        old=best.copy()
        for m,t in ms:
            best[m]=1
            for a,n in old.items():
                z=a&m;best[z]=min(best.get(z,k+1),n+1)
    return best

def minima(kind,q,bank,minimum_report=None):
    if kind=='divisibility':
        d,atoms=B.parse(q);local,glob=B.recover(q,bank,True)
        if minimum_report is None or not PL.verify(q,bank,minimum_report):raise ValueError('verified minimum-modulus bank required')
        rows=minimum_report['minima'];ranks={m:len(ws) for m,ws in glob.items()};k=len(atoms)
    elif kind in ('linear','affine','weighted'):
        mod={'linear':L,'affine':A,'weighted':W}[kind];ds,rows=mod.recover(q,bank);k=len(q['atoms'] if kind=='weighted' else q['forms']);ranks=min_prime_ranks(bank['local_minimum_exponents'],k)
    else:raise ValueError('minimum modulus not defined for this kind')
    if {a['pattern'] for a in rows}!=set(ranks):raise ArithmeticError('minimum/rank coverage')
    return k,{a['pattern']:a['modulus'] for a in rows},ranks

def search(k,costs,ranks,top=50):
    if type(top) is not int or not 0<=top<=1000:raise ValueError('top count')
    patterns=sorted(costs,key=lambda x:(costs[x],x));full=(1<<len(patterns))-1;pos=[sum(1<<i for i,m in enumerate(patterns) if m>>j&1) for j in range(k)]
    order=sorted(set(ranks.values()));rank_masks={n:sum(1<<i for i,m in enumerate(patterns) if ranks[m]==n) for n in order};hist=Counter();rh=Counter();deep=0;deep_rank=0;largest=[];prime_hardest=[];serial=0
    def mod_cost(mask):return costs[patterns[(mask&-mask).bit_length()-1]]
    def rank_cost(mask):return next(n for n,z in rank_masks.items() if z&mask)
    def keep(heap,score,obj):
        nonlocal serial
        if not top:return
        serial+=1;entry=(score,serial,obj)
        if len(heap)<top:heappush(heap,entry)
        elif entry[:2]>heap[0][:2]:heapreplace(heap,entry)
    for j in range(k):
        cols=[i for i in range(k) if i!=j]
        def visit(i,prem,p):
            nonlocal deep,deep_rank
            if not p:return
            if i==len(cols):
                for y in (0,1):
                    opposite=(full^pos[j]) if y else pos[j];bad=p&opposite
                    if not bad:continue
                    c=mod_cost(bad);rank=rank_cost(bad);hist[c]+=1;rh[rank]+=1
                    # Every drop still contains original counterexample, so
                    # minima never increase. Strict decrease is a certificate
                    # that each retained assumption contributes to the delay.
                    drops=[];dr=[]
                    for ix,(a,b,v) in enumerate(prem):
                        z=opposite
                        for zix,(_,_,m) in enumerate(prem):
                            if zix!=ix:z&=m
                        drops.append(mod_cost(z));dr.append(rank_cost(z))
                    w=patterns[(bad&-bad).bit_length()-1];rp=patterns[((bad&rank_masks[rank])&-(bad&rank_masks[rank])).bit_length()-1]
                    obj={'premise':[[a,b] for a,b,_ in prem],'target':[j,y],'minimum_modulus':c,'counterpattern':w,'minimum_distinct_primes':rank,'prime_counterpattern':rp,'drop_moduli':drops,'drop_prime_ranks':dr}
                    if all(z<c for z in drops):deep+=1;keep(largest,(c,-len(prem),rank),obj)
                    if all(z<rank for z in dr):deep_rank+=1;keep(prime_hardest,(rank,-len(prem),c),obj)
                return
            a=cols[i];visit(i+1,prem,p);visit(i+1,prem+[(a,0,full^pos[a])],p&(full^pos[a]));visit(i+1,prem+[(a,1,pos[a])],p&pos[a])
        visit(0,[],full)
    return {'refuted':sum(hist.values()),'minimum_modulus_histogram':[[m,c] for m,c in sorted(hist.items())],'minimum_prime_count_histogram':[[m,c] for m,c in sorted(rh.items())],
            'threshold_irredundant_count':deep,'prime_threshold_irredundant_count':deep_rank,'largest_minimum_moduli':[x[2] for x in sorted(largest,reverse=True)],'most_prime_factors':[x[2] for x in sorted(prime_hardest,reverse=True)],'top':top}

def solve(kind,q,bank,minimum_report=None,top=50):
    k,costs,ranks=minima(kind,q,bank,minimum_report);return {'schema':SCHEMA,'kind':kind,'request_sha256':digest(q),'bank_sha256':digest(bank),'minimum_sha256':digest(minimum_report) if minimum_report is not None else None,**search(k,costs,ranks,top)}

def verify(kind,q,bank,r,minimum_report=None):
    try:return solve(kind,q,bank,minimum_report,r['top'])==r
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,ArithmeticError,L.Limit):return False
