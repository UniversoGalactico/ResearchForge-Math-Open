"""One reproducible exact discovery campaign from a declared arithmetic bank.
Never upgrades finite feature records to universal truth. Proofs are scoped to
literal semantics of the chosen engine; proof-of-original-problem is external.
"""
from tools_m225.common import digest
from . import boolean_divisibility as B,polynomial_modular as P,linear_divisibility as L,affine_divisibility as A,weighted_divisibility as W,concepts as C,prime_layers as PL,ranked as R
SCHEMA='rf.m281.pipeline.v1'
ENGINES={'divisibility':B,'modular':P,'linear':L,'affine':A,'weighted':W}

def parse(q):
    if type(q) is not dict or set(q)!={'kind','request','queries','concepts','options'}:raise ValueError('pipeline fields')
    kind=q['kind'];r=q['request'];qs=q['queries'];cs=q['concepts'];o=q['options']
    if kind not in ENGINES:raise ValueError('kind')
    mod=ENGINES[kind];mod.parse(r);k=len(r['forms'] if kind in ('linear','affine') else r['atoms'])
    if type(qs) is not list or len(qs)>32 or type(cs) is not list or len(cs)>16 or type(o) is not dict or set(o)!={'max_laws','top','max_candidates','basis','ranked'}:raise ValueError('pipeline options')
    if type(o['max_laws']) is not int or not 0<=o['max_laws']<=10000 or type(o['top']) is not int or not 0<=o['top']<=1000 or type(o['max_candidates']) is not int or not 1<=o['max_candidates']<=5000000 or type(o['basis']) is not bool or type(o['ranked']) is not bool:raise ValueError('options bounds')
    for f in qs:B.formula_eval(f,0,k)
    for t in cs:
        if type(t) is not dict or set(t)!={'target','features'}:raise ValueError('concept fields')
        C.concept_inputs(k,t['target'],t['features'])
    return kind,r,qs,cs,o,k

def bank_verify(kind,q,b,complete=True):
    m=ENGINES[kind]
    if kind in ('divisibility','modular'):return m.verify(q,b,complete)
    return m.verify(q,b)

def summary(z):
    b=z['bank'];d=z.get('discovery');c=z.get('basis');rank=z.get('ranked');m=z.get('minimum_moduli')
    return {'bank_status':b['status'],'patterns':len(b.get('global_patterns',b.get('patterns',[]))),
        'candidate_count':d['candidate_count'] if d else 0,'law_counts':d['counts'] if d else {},'minimal_nonvacuous':d['minimal_count'] if d else 0,
        'prime_clauses':len(c['prime_clauses']) if c else None,'irredundant_basis':len(c['irredundant_basis']) if c else None,
        'threshold_irredundant':rank['threshold_irredundant_count'] if rank else None,'largest_minimum_modulus':rank['minimum_modulus_histogram'][-1][0] if rank and rank['minimum_modulus_histogram'] else None,
        'largest_minimum_distinct_primes':rank['minimum_prime_count_histogram'][-1][0] if rank and rank['minimum_prime_count_histogram'] else None,
        'minimum_moduli_status':m['status'] if m else None,'queries':len(z.get('queries',[])),'concepts':len(z.get('concepts',[]))}

def run(q,seconds=90,cap=None):
    kind,request,qs,cs,o,k=parse(q);mod=ENGINES[kind];meta={'schema':SCHEMA,'request_sha256':digest(q),'kind':kind}
    if kind=='modular':b=mod.solve(request,cap or 1000000)
    elif kind=='divisibility':b=mod.solve(request,seconds=seconds)
    else:b=mod.solve(request,seconds=seconds,op_cap=cap or 15000000)
    out={**meta,'bank':b,'status':'INCOMPLETE_BANK','discovery':None,'basis':None,'ranked':None,'minimum_moduli':None,'queries':[],'concepts':[],'skipped':[]}
    if b['status']!='COMPLETE':out['summary']=summary(out);return out
    if not bank_verify(kind,request,b):raise ArithmeticError('bank failed verification')
    out['status']='COMPLETE_BANK';count=2*k*3**(k-1)
    if count<=o['max_candidates']:out['discovery']=mod.discover(request,b,o['max_laws'])
    else:out['skipped'].append('candidate_count_limit')
    if o['basis']:out['basis']=C.basis(kind,request,b)
    if o['ranked']:
        if kind=='modular':out['skipped'].append('fixed_moduli_no_parametric_minimum')
        elif count>o['max_candidates']:out['skipped'].append('ranked_candidate_count_limit')
        else:
            m=PL.solve(request,b) if kind=='divisibility' else None;out['minimum_moduli']=m
            if m is None or m['status']=='COMPLETE':out['ranked']=R.solve(kind,request,b,m,o['top'])
            else:out['skipped'].append('minimum_moduli_budget')
    out['queries']=[PL.smallest_counterexample(request,b,out['minimum_moduli'],f) if kind=='divisibility' and out['minimum_moduli'] is not None and out['minimum_moduli']['status']=='COMPLETE' else mod.decide(request,b,f) for f in qs]
    out['concepts']=[C.synthesize(kind,request,b,t['target'],t['features']) for t in cs];out['summary']=summary(out);return out

def verify(q,out):
    try:
        kind,request,qs,cs,o,k=parse(q);mod=ENGINES[kind]
        if out['schema']!=SCHEMA or out['kind']!=kind or out['request_sha256']!=digest(q) or out['status']!='COMPLETE_BANK' or out['summary']!=summary(out) or not bank_verify(kind,request,out['bank']):return False
        b=out['bank'];d=out['discovery'];c=out['basis'];r=out['ranked'];m=out['minimum_moduli'];skipped=[];count=2*k*3**(k-1)
        if count<=o['max_candidates']:
            if d!=mod.discover(request,b,o['max_laws']):return False
        elif d is not None:return False
        else:skipped.append('candidate_count_limit')
        if o['basis']:
            if not C.verify_basis(kind,request,b,c):return False
        elif c is not None:return False
        if not o['ranked']:
            if r is not None or m is not None:return False
        elif kind=='modular':
            if r is not None or m is not None:return False
            skipped.append('fixed_moduli_no_parametric_minimum')
        elif count>o['max_candidates']:
            if r is not None or m is not None:return False
            skipped.append('ranked_candidate_count_limit')
        else:
            if kind=='divisibility':
                if m is None or not PL.verify(request,b,m):return False
            elif m is not None:return False
            if r is None or r['top']!=o['top'] or not R.verify(kind,request,b,r,m):return False
        if skipped!=out['skipped']:return False
        expected=[PL.smallest_counterexample(request,b,m,f) if kind=='divisibility' and m is not None else mod.decide(request,b,f) for f in qs]
        if expected!=out['queries'] or len(cs)!=len(out['concepts']):return False
        return all(x['target']==t['target'] and x['features']==sorted(t['features']) and C.verify_concept(kind,request,b,x) for t,x in zip(cs,out['concepts']))
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,ArithmeticError,L.Limit):return False
