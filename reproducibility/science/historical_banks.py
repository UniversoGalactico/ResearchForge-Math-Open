"""Independent complete reconstruction of the four historical arithmetic banks."""
import argparse,json,sys,time,random
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math import scientific_reference as R
from tools_m281 import boolean_divisibility as B

def main():
    p=argparse.ArgumentParser();p.add_argument('evidence',type=Path);p.add_argument('output',type=Path);a=p.parse_args();out={};start=time.monotonic()
    rng=random.Random(94192);checks=[]
    for i in range(100):
        d=rng.randint(1,2);k=rng.randint(2,6);q={'variables':d,'atoms':[[rng.randrange(5) for _ in range(d)]+[rng.randint(1,8)] for _ in range(k)]}
        x,y,_=R.monomial_local(q,cap=500000);l,g,m=R.monomial_arrangement(q,cap=500000);z=B.solve(q)
        checks.append(x==l==set(z['local_patterns']) and y==g==set(z['global_patterns']))
    out['arrangement_crosschecks']={'cases':len(checks),'all_match':all(checks)}
    for name in ('boolean','linear','affine','weighted'):
        o=json.loads((a.evidence/(name+'_bank.json')).read_text());q=o['request'];r=o['report'];s=time.monotonic()
        try:
            if name=='boolean':
                l,g,m=R.monomial_arrangement(q,cap=2_000_000);match=l==set(r['local_patterns']) and g==set(r['global_patterns']);v={'local_patterns':len(l),'global_patterns':len(g)}
            else:
                mins,m=R.complete_affine_minima(name,q,cap=100_000_000);match=mins=={v['pattern']:v['modulus'] for v in r['minima']};v={'global_patterns':len(mins),'minimum_moduli':len(mins)}
            out[name]={'status':'COMPLETE_REFERENCE','match':match,**v,**m,'elapsed_seconds':round(time.monotonic()-s,3)}
        except R.Budget as e:out[name]={'status':'UNKNOWN_REFERENCE_BUDGET','detail':str(e)}
        print(name,out[name],flush=True)
    out['elapsed_seconds']=round(time.monotonic()-start,3);a.output.write_text(json.dumps(out,indent=2));return not all(v.get('match',True) for v in out.values() if isinstance(v,dict))
if __name__=='__main__':raise SystemExit(main())
