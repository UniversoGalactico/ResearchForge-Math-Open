#!/usr/bin/env python3
"""Mass conjecture laboratory: exact feature-record campaigns and replay."""
import argparse,json,sys
from pathlib import Path
from tools_m279 import campaign,gtc,box,refine

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=['run','verify','gtc','box','verify-box','prove','prove-batch','refine','verify-refine']);p.add_argument('request',nargs='?');p.add_argument('--report');p.add_argument('--base');p.add_argument('--interpretation');p.add_argument('--law',type=int);p.add_argument('--proof-limit',type=int,default=20);p.add_argument('--formal',action='store_true');p.add_argument('--output');p.add_argument('--max-a',type=int,default=32);p.add_argument('--limit',type=int,default=50000);p.add_argument('--request-output');a=p.parse_args()
    q=gtc.dataset(a.max_a,a.limit) if a.mode=='gtc' else json.loads(Path(a.request).read_text())
    if a.request_output:Path(a.request_output).write_text(json.dumps(q,indent=2))
    if a.mode in ('refine','verify-refine'):
        base=json.loads(Path(a.base).read_text())
        if a.mode=='verify-refine':
            ok=refine.verify(q,base,json.loads(Path(a.report).read_text()));print(json.dumps({'verified':ok}));return 0 if ok else 2
        r=refine.run(q,base)
        if a.output:Path(a.output).write_text(json.dumps(r,separators=(',',':')))
        print(json.dumps(r['summary'],indent=2));return 0
    if a.mode in ('prove','prove-batch'):
        from tools_m279 import proof
        i=json.loads(Path(a.interpretation).read_text());report=json.loads(Path(a.report).read_text())
        if a.mode=='prove-batch':
            r=proof.batch(q,report,i['domain'],i['target'],a.proof_limit,a.formal)
            if a.output:Path(a.output).write_text(json.dumps(r,indent=2))
            print(json.dumps({'attempted':r['attempted'],'eligible':r['eligible'],'checked':sum(x['arithmetic_verified'] for x in r['results']),'lean_checked':sum(x['lean_checked'] for x in r['results'])}));return 0
        r=proof.run(q,report,a.law,i['domain'],i['target'],a.formal)
        if a.output:Path(a.output).write_text(json.dumps(r,indent=2))
        print(json.dumps(r,indent=2));return 0 if r['arithmetic_verified'] and (not a.formal or r['lean_checked']) else 2
    if a.mode in ('verify','verify-box'):
        ok=(box.verify if a.mode=='verify-box' else campaign.verify)(q,json.loads(Path(a.report).read_text()));print(json.dumps({'verified':ok}));return 0 if ok else 2
    r=box.run(q) if a.mode=='box' else campaign.run(q)
    if a.output:Path(a.output).write_text(json.dumps(r,separators=(',',':')))
    print(json.dumps((r['campaign'] if a.mode=='box' else r)['summary'],indent=2));return 0
if __name__=='__main__':sys.exit(main())
