#!/usr/bin/env python3
"""Exhaustive mixed-prime/power and multi-coordinate CRT differential sweep.
Reference uses one full common-period truth table per atom, without CRT.
"""
import argparse,json,sys,time,itertools,math
from pathlib import Path
from collections import Counter
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT));sys.path.insert(0,str(ROOT/'researchforge_math/_engine'))
from researchforge_math.scientific_reference import crt_atom
from tools_m281 import crt

def run(d,moduli,shard,shards):
    start=time.monotonic();forms=[('x',i,i) for i in range(d)]+[(k,i,j) for i,j in itertools.combinations(range(d),2) for k in ('sum','diff','prod')];atoms=[[list(x),'mod',m,r] for x in forms for m in moduli for r in range(m)];period=math.lcm(*moduli);rows=list(itertools.product(range(period),repeat=d));full=(1<<len(rows))-1;ms=[]
    for g in atoms:
        b=bytearray((len(rows)+7)//8)
        for i,row in enumerate(rows):
            if crt_atom(g,row):b[i//8]|=1<<(i%8)
        ms.append(int.from_bytes(b,'little'))
    c=Counter();fail=[];N=len(atoms)
    for seq,gs in enumerate(itertools.chain([()],itertools.combinations(range(N),1),itertools.combinations(range(N),2))):
        if seq%shards!=shard:continue
        prem=full
        for i in gs:prem &= ms[i]
        g=[atoms[i] for i in gs]
        for j,t in enumerate(atoms):
            for y in (0,1):
                bad=prem&(full^ms[j] if y else ms[j]);expected='REFUTED_INTEGER_SEQUENT' if bad else 'PROVED_PERIODIC_SEQUENT' if prem else 'PROVED_VACUOUS_SEQUENT';z=crt.check(g,t,y,cap=1000000);c['cases']+=1;c[expected]+=1
                if z['status']!=expected or not crt.verify(g,t,y,z):
                    c['discrepancies']+=1
                    if len(fail)<20:fail.append({'guards':g,'target':t,'truth':y,'expected':expected,'actual':z})
        if c['cases']%(2*N*500)==0:print('progress',c['cases'],flush=True)
    return {'variables':d,'moduli':moduli,'period':period,'reference_rows':len(rows),'atoms':N,'shard':shard,'shards':shards,'counts':dict(c),'failures':fail,'elapsed_seconds':round(time.monotonic()-start,3)}

def main():
    p=argparse.ArgumentParser();p.add_argument('d',type=int);p.add_argument('moduli');p.add_argument('shard',type=int);p.add_argument('shards',type=int);p.add_argument('out',type=Path);a=p.parse_args();z=run(a.d,list(map(int,a.moduli.split(','))),a.shard,a.shards);a.out.write_text(json.dumps(z,indent=2));print(z,flush=True);return bool(z['failures'])
if __name__=='__main__':raise SystemExit(main())
