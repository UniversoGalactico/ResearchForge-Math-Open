"""Full independent rankings of the four historical banks and local/global gaps."""
import argparse,json,sys,time
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT))
from researchforge_math import scientific_reference as R

def audit_one(kind,q,z):
    if kind=='divisibility':costs,ranks,details=R.monomial_minima(q,cap=100_000_000)
    else:costs,ranks,details=R.complete_affine_minima(kind,q,cap=100_000_000,return_ranks=True)
    k=len(q.get('atoms',q.get('forms')));summary,top,topr,used=R.rank_summary(k,costs,ranks,cap=100_000_000)
    ok=all(z.get(a)==b for a,b in summary.items())
    def scores(rows,prime):
        out=[]
        for x in rows:
            j,y=x['target'];gs=x['premise']
            def wrong(p,drop=-1):return (p>>j&1)!=y and all(t==drop or (p>>i&1)==b for t,(i,b) in enumerate(gs))
            bad=[p for p in costs if wrong(p)];c=min(costs[p] for p in bad);n=min(ranks[p] for p in bad)
            assert (c,n)==(x['minimum_modulus'],x['minimum_distinct_primes'])
            assert x['counterpattern'] in bad and costs[x['counterpattern']]==c and x['prime_counterpattern'] in bad and ranks[x['prime_counterpattern']]==n
            ds=[min(costs[p] for p in costs if wrong(p,t)) for t in range(len(gs))];dr=[min(ranks[p] for p in costs if wrong(p,t)) for t in range(len(gs))]
            assert ds==x['drop_moduli'] and dr==x['drop_prime_ranks']
            assert all(a<(n if prime else c) for a in (dr if prime else ds))
            out.append((n,-len(gs),c) if prime else (c,-len(gs),n))
        return out
    ok=ok and scores(z['largest_minimum_moduli'],False)==top[:z['top']] and scores(z['most_prime_factors'],True)==topr[:z['top']]
    return {'match':ok,**summary,'minima':len(costs),'max_minimum_modulus':max(costs.values()),'max_minimum_prime_count':max(ranks.values()),'top_entries_checked':len(z['largest_minimum_moduli'])+len(z['most_prime_factors']),'work_used':used+details['work_used']},costs,ranks

def gap_check(q,mins,ranks,z):
    k=len(q['atoms']);power=[3**j for j in range(k)];size=3**k;rank=[None]*size
    for p,n in ranks.items():
        cells=[0]
        for j in range(k):cells += [a+power[j]*(2 if p>>j&1 else 1) for a in cells]
        for a in cells:rank[a]=n if rank[a] is None else min(n,rank[a])
    counts=Counter();rc=Counter()
    for idx in range(size):
        for j in range(k):
            if idx//power[j]%3:continue
            for y in (0,1):
                r=rank[idx+(2-y)*power[j]]
                if r is None:continue
                if r==1:counts['REFUTABLE_BY_PRIME_POWER']+=1
                else:counts['LOCAL_TRUE_GLOBAL_FALSE' if rank[idx]==1 else 'LOCAL_VACUOUS_GLOBAL_FALSE']+=1;rc[r]+=1
    key=lambda c:{str(k):v for k,v in c.items()}
    return {'match':dict(counts)==z['counts'] and key(rc)==z['gap_laws_by_minimum_primes'] and key(Counter(ranks.values()))==z['global_patterns_by_minimum_primes'],'counts':dict(counts),'gap_laws_by_minimum_primes':key(rc),'global_patterns_by_minimum_primes':key(Counter(ranks.values()))}

def main():
    a=argparse.ArgumentParser();a.add_argument('evidence',type=Path);a.add_argument('out',type=Path);v=a.parse_args();t=time.monotonic();r=json.loads((v.evidence/'ranked.json').read_text());out={}
    for kind,b in r.items():
        q=json.loads((v.evidence/(('boolean' if kind=='divisibility' else kind)+'_bank.json')).read_text())['request'];s,mins,ranks=audit_one(kind,q,b['ranked']);out[kind]=s;print(kind,s,flush=True)
        if kind=='divisibility':
            old=json.loads((v.evidence/'prime_layers.json').read_text());out['monomial_minima_match']=mins=={a['pattern']:a['modulus'] for a in old['minimum_moduli']['minima']};out['gaps']=gap_check(q,mins,ranks,old['gaps'])
    out['elapsed_seconds']=round(time.monotonic()-t,3);out['all_match']=out['monomial_minima_match'] and all(z['match'] for z in out.values() if isinstance(z,dict));v.out.write_text(json.dumps(out,indent=2));return not out['all_match']
if __name__=='__main__':raise SystemExit(main())
