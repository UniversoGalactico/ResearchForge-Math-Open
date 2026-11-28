"""Independent complete minima differential campaign with targeted degeneracies."""
import json,sys,time,random
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math.scientific_reference import complete_affine_minima,Budget
from tools_m281 import linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W

def main(n=180):
    rng=random.Random(81403);cnt=Counter();fail=[];start=time.monotonic();maxima=Counter()
    for i in range(n):
        kind=['linear','affine','weighted'][i%3];d=rng.randint(1,3);k=rng.randint(2,5);width=d+(kind!='linear');forms=[[rng.choice([-64,-32,-17,-11,-6,-2,-1,0,0,1,2,6,11,17,32,64]) for _ in range(width)] for j in range(k)]
        if i%4==0:forms[-1]=forms[0][:]
        if i%7==0:forms[0]=[0]*width
        if i%11==0 and width>d:forms[0]=[0]*d+[rng.choice([1,2,16,63])]
        q={'variables':d,'atoms':[{'form':f,'power':rng.randint(1,8)} for f in forms]} if kind=='weighted' else {'variables':d,'forms':forms}
        try:m,info=complete_affine_minima(kind,q,cap=2_000_000)
        except Budget:cnt['reference_budget']+=1;continue
        z={'linear':L,'affine':A,'weighted':W}[kind].solve(q,seconds=15)
        if z['status']!='COMPLETE':cnt['engine_unknown']+=1;continue
        ref={x['pattern']:x['modulus'] for x in z['minima']};cnt['cases']+=1;cnt['patterns']+=len(m);cnt[kind]+=1
        for key,val in info.items():maxima[key]=max(maxima[key],val)
        if ref!=m:fail.append({'case':i,'kind':kind,'request':q,'native':ref,'reference':m})
    out={'seed':81403,'requested':n,'counts':dict(cnt),'maxima':dict(maxima),'failures':fail,'elapsed_seconds':round(time.monotonic()-start,3)}
    (Path(sys.argv[2]) if len(sys.argv)>2 else Path(__file__).parent/'complete_minima.json').write_text(json.dumps(out,indent=2));print(out);return bool(fail)
if __name__=='__main__':raise SystemExit(main(int(sys.argv[1]) if len(sys.argv)>1 else 180))
