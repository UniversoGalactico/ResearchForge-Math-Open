"""Independent replay of all 979 stored CRT sequents by full residue domains,
including the 125 formerly budget-limited cases, and recorded hybrid witnesses.
"""
import argparse,json,sys,time
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math import science,scientific_reference as R
from tools_m281 import crt,rooted_factor

def main():
    p=argparse.ArgumentParser();p.add_argument('evidence',type=Path);p.add_argument('out',type=Path);a=p.parse_args();t=time.monotonic();c=Counter();fail=[];unresolved=[]
    for x in json.loads((a.evidence/'crt_m280_replay.json').read_text()):
        q={k:x[k] for k in ('guards','target','truth')};r=x['result'];ref=R.crt_full(q['guards'],q['target'],q['truth'],cap=1000000);c['cases']+=1;c[ref['status']]+=1;c['assignments']+=ref['assignments'];c['rescued']+=x['old']=='UNKNOWN_BUDGET';fields= science.check_native_fields('crt',q,r,10000000);issues,skip=science.crt_components_audit(q,r,10000000);c['component_sets_checked']+=1
        if skip:unresolved.append({'law':x['law'],'skipped':skip})
        if ref['status']!=r['status'] or not crt.verify(q['guards'],q['target'],q['truth'],r) or issues or fields:fail.append({'law':x['law'],'reference':ref,'issues':issues+fields})
        if c['cases']%100==0:print('progress',c['cases'],flush=True)
    for name,mode in [('hybrid_large','hybrid'),('hybrid_padic','hybrid-padic')]:
        v=json.loads((a.evidence/(name+'.json')).read_text());print(name,list(v),flush=True)
        q=v['request'];r=v['report'];ok,details=R.rooted_collision(mode,q,r,1000000);c['historical_concrete_collisions']+=1
        if not ok:fail.append({'mode':mode,'details':details})
    z={'counts':dict(c),'failures':fail,'skipped_component_checks':unresolved,'elapsed_seconds':round(time.monotonic()-t,3)};a.out.write_text(json.dumps(z,indent=2));print(z,flush=True);return bool(fail)
if __name__=='__main__':raise SystemExit(main())
