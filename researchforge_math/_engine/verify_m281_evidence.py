#!/usr/bin/env python3
"""Replay M281 certificates. Use only trusted local Lean source/runtime."""
import argparse,json,re,time
from pathlib import Path
from tools_m281 import (boolean_divisibility as B,linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W,crt,observation,gtc_adapter,rooted,rooted_factor,hybrid,hybrid_padic,threshold,ideal_divisibility as I,pipeline,prime_layers,concepts,ranked)

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('directory',type=Path);p.add_argument('--lean-bin');a=p.parse_args();e=a.directory
    load=lambda n:json.loads((e/(n+'.json')).read_text());start=time.monotonic();results={};banks={}
    def check(name,ok):
        if not ok:raise RuntimeError('verification failed: '+name)
        results[name]=True;print(name,'verified',flush=True)
    for name,kind,m in [('boolean_bank','divisibility',B),('linear_bank','linear',L),('affine_bank','affine',A),('weighted_bank','weighted',W)]:
        x=load(name);q,b,d=x['request'],x['report'],x['discovery'];banks[kind]=(q,b)
        check(name,m.verify(q,b) and m.discover(q,b,d['max_laws'])==d)
    q,b=banks['divisibility'];x=load('prime_layers');mins=x['minimum_moduli'];check('prime_layers',x['request']==q and prime_layers.verify_gaps(q,b,x['gaps']) and prime_layers.verify(q,b,mins))
    x=load('concepts');check('concepts',concepts.verify_basis('divisibility',q,b,x['basis']) and all(concepts.verify_concept('divisibility',q,b,v) for v in x['concepts']))
    x=load('ranked');check('ranked',all(ranked.verify(k,*banks[k],v['ranked'],mins if k=='divisibility' else None) for k,v in x.items()))
    x=load('crt_m280_replay');check('979 CRT sequents',len(x)==979 and all(crt.verify(v['guards'],v['target'],v['truth'],v['result'],cap=1000000) for v in x))
    x=load('observation');q,params=gtc_adapter.dataset(100);check('observation',q==x['request'] and params==x['parameters'] and observation.verify(q,x['report_full']) and x['report_full']['complete'])
    check('rooted_hunt',rooted.verify_hunt(load('rooted_hunt')))
    x=load('rooted_best_alternation');check('alternation',threshold.line_verify(x['request'],x['report']))
    for n,m in [('hybrid_large',hybrid),('hybrid_padic',hybrid_padic),('pipeline',pipeline)]:
        x=load(n);check(n,m.verify(x['request'],x['report']))
    for n,m in [('rooted_compact',rooted_factor),('ideal_cases',I)]:check(n,all(m.verify(x['request'],x['report']) for x in load(n)))
    if a.lean_bin:
        from tools_m272 import runtime
        exe,identity=runtime.identity(a.lean_bin);bundle=[]
        for f in sorted((Path(__file__).resolve().parent/'formal/m281').glob('*.lean')):
            source=f.read_text();ns=re.search(r'^namespace (\w+)$',source,re.M).group(1);names=[ns+'.'+x for x in re.findall(r'^#print axioms ([\w.]+)\s*$',source,re.M)];bundle.append((f.name,source,names))
        r=runtime.run_bundle(bundle,exe,timeout=120);check('lean',r['status']=='LEAN_CHECKED' and len(r['axioms'])==167);results['lean_identity']=identity;results['lean_axioms']=r['axioms']
    print(json.dumps({'status':'VERIFIED','checks':results,'seconds':round(time.monotonic()-start,3)}));return 0
if __name__=='__main__':raise SystemExit(main())
