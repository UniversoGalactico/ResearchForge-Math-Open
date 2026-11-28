#!/usr/bin/env python3
"""RF-M281: exact discovery, structural refutation and proof certificates.
Local CLI only; never evaluate code from JSON. See README_M281.md.
"""
import argparse,json,sys
from pathlib import Path
from tools_m281 import (crt,valuation,observation,threshold,boolean_divisibility as B,polynomial_modular as P,prime_layers,concepts,rooted,rooted_universal,hybrid,hybrid_padic,asymptotic,primecert,formal,formal_crt,linear_divisibility as LD,affine_divisibility as AD,weighted_divisibility as WD,ideal_divisibility as ID,formal_ideal,pipeline,ranked,rooted_factor)

MODES=('crt','valuation','sharp','observe','threshold','alternation','divisibility','modular','linear','affine','weighted','ideal','pipeline','ranked','gaps','minimum-modulus','basis','concept','discover','decide','smallest-counterexample','rooted-hunt','rooted-factor','rooted-bank','hybrid','hybrid-padic','asymptotic','prime','lean-bank','lean-crt','lean-ideal')
def dispatch(mode,q,bank=None,report=None,*,kind='divisibility',cap=None,seconds=None):
    if mode=='crt':
        args=(q['guards'],q['target'],q['truth']);return crt.verify(*args,report) if report is not None else crt.check(*args,cap=cap or 100000)
    if mode=='pipeline':return pipeline.verify(q,report) if report is not None else pipeline.run(q,seconds=seconds or 90,cap=cap)
    if mode=='ideal':return ID.verify(q,report) if report is not None else ID.solve(q,seconds=seconds or 10,node_cap=cap or 100000)
    if mode=='valuation':return valuation.verify(q,report) if report is not None else valuation.solve(q,seconds=seconds or 3)
    if mode=='sharp':return valuation.opt_verify(q,report) if report is not None else valuation.optimize(q,seconds=seconds or 3)
    if mode=='observe':return observation.verify(q,report) if report is not None else observation.solve(q,cap or 5000000)
    if mode=='threshold':return threshold.verify(q,report) if report is not None else threshold.solve(q,seconds or 8)
    if mode=='alternation':return threshold.line_verify(q,report) if report is not None else threshold.line_solve(q)
    if mode=='divisibility':return B.verify(q,report,False) if report is not None else B.solve(q,seconds or 60)
    if mode=='modular':return P.verify(q,report,False) if report is not None else P.solve(q,cap or 1000000)
    if mode in ('linear','affine','weighted'):
        m={'linear':LD,'affine':AD,'weighted':WD}[mode]
        return m.verify(q,report) if report is not None else m.solve(q,seconds=seconds or 90,op_cap=cap or 15000000)
    if mode=='rooted-hunt':return rooted.verify_hunt(report) if report is not None else rooted.hunt(q.get('start',424),q.get('stop',800))
    if mode=='rooted-factor':return rooted_factor.verify(q,report) if report is not None else rooted_factor.solve(q,seconds or 20)
    if mode=='rooted-bank':return rooted_universal.verify(q,report) if report is not None else rooted_universal.solve(q)
    if mode in ('hybrid','hybrid-padic','asymptotic'):
        m={'hybrid':hybrid,'hybrid-padic':hybrid_padic,'asymptotic':asymptotic}[mode]
        return m.verify(q,report) if report is not None else m.solve(q,seconds=seconds or 20) if mode!='asymptotic' else m.solve(q)
    if mode=='prime':return primecert.verify(q['prime'],report) if report is not None else primecert.prove(q['prime'],seconds=seconds or 5)
    if mode=='lean-ideal':
        if report is not None:raise ValueError('Lean export is not kernel replay')
        return formal_ideal.source(q)[0]
    if mode=='lean-crt':
        if report is not None:raise ValueError('Lean export is source generation, not kernel verification')
        return formal_crt.source(q)
    if bank is None:raise ValueError('mode requires --bank complete certificate')
    if mode in ('concept','decide','smallest-counterexample'):
        request=q['request']
    else:request=q
    if mode=='ranked':
        return ranked.verify(kind,q['request'],bank,report,q.get('minimum_report')) if report is not None else ranked.solve(kind,q['request'],bank,q.get('minimum_report'),q.get('top',50))
    if mode=='gaps':return prime_layers.verify_gaps(q,bank,report) if report is not None else prime_layers.gap_discovery(q,bank)
    if mode=='minimum-modulus':return prime_layers.verify(q,bank,report) if report is not None else prime_layers.solve(q,bank,cap or 1000000)
    if mode=='basis':return concepts.verify_basis(kind,q,bank,report) if report is not None else concepts.basis(kind,q,bank)
    if mode=='concept':
        if report is not None:return report.get('target')==q['target'] and report.get('features')==sorted(q['features']) and concepts.verify_concept(kind,request,bank,report)
        return concepts.synthesize(kind,request,bank,q['target'],q['features'],cap or 100000)
    if mode=='discover':
        m={'divisibility':B,'modular':P,'linear':LD,'affine':AD,'weighted':WD}[kind]
        return m.discover(q,bank,report['max_laws'])==report if report is not None else m.discover(q,bank,cap or 10000)
    if mode=='decide':
        m={'divisibility':B,'modular':P,'linear':LD,'affine':AD,'weighted':WD}[kind];out=m.decide(request,bank,q['formula']);return out==report if report is not None else out
    if mode=='smallest-counterexample':
        out=prime_layers.smallest_counterexample(request,bank,q['minimum_report'],q['formula']);return out==report if report is not None else out
    if mode=='lean-bank':
        if report is not None:raise ValueError('Lean export is source generation, not kernel verification')
        return formal.source(q,bank)
    raise ValueError('mode')

def main(argv=None):
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('mode',choices=MODES);p.add_argument('request');p.add_argument('--bank');p.add_argument('--verify');p.add_argument('--kind',choices=['divisibility','modular','linear','affine','weighted'],default='divisibility');p.add_argument('--cap',type=int);p.add_argument('--seconds',type=float);p.add_argument('--output');a=p.parse_args(argv)
    def load(path):
        p=Path(path)
        if p.stat().st_size>128*1024*1024:raise ValueError('JSON file budget')
        return json.loads(p.read_text(encoding='utf-8'))
    try:
        if a.cap is not None and a.cap<1:raise ValueError('positive cap required')
        if a.seconds is not None and not 0<a.seconds<=120:raise ValueError('seconds budget')
        out=dispatch(a.mode,load(a.request),load(a.bank) if a.bank else None,load(a.verify) if a.verify else None,kind=a.kind,cap=a.cap,seconds=a.seconds)
        wire=out if isinstance(out,str) else json.dumps({'verified':out} if type(out) is bool else out,separators=(',',':'),ensure_ascii=False)
        if a.output:Path(a.output).write_text(wire+'\n',encoding='utf-8')
        else:print(wire)
        return 2 if a.verify and out is not True else 0
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,OSError,ArithmeticError,RecursionError) as e:
        print(json.dumps({'status':'INVALID_OR_BUDGET','error':str(e)[:300]}),file=sys.stderr);return 2
if __name__=='__main__':raise SystemExit(main())
