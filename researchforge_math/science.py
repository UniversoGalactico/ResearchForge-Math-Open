"""Scientific claim audit, separate from engine replay and authenticity.

The independent reference algorithms use small exact domains. Exceeding a
budget returns UNKNOWN_REFERENCE_BUDGET, not agreement. Native replay and a
reference check are not an external human review or a Lean kernel check.
"""
from __future__ import annotations
import argparse,math,os,sys,tempfile,time,subprocess,hashlib
from pathlib import Path
from . import integrity
from collections import Counter
from fractions import Fraction
from itertools import product
from . import api,wire
from .registry import MODES
from . import scientific_reference as R

SCHEMA='rf.scientific.audit.v1'
MAX_WORK=100_000_000
REFERENCE_MODES=('crt','modular','divisibility','linear','affine','weighted','observe','alternation','threshold','valuation','sharp','prime','rooted-factor','decide','discover','concept','basis','pipeline','ideal','prove','prove-batch','minimum-modulus','smallest-counterexample','gaps','ranked','campaign','refine','box','freeze','audit','periodic','asymptotic','rooted-hunt','rooted-bank','hybrid','hybrid-padic','gtc-dataset')


def claims_scope(mode):
    spec=MODES[mode]
    if spec.verifier=='export':return 'SOURCE_ONLY_NOT_KERNEL_CHECKED'
    if spec.scope=='finite_records':return 'DECLARED_RECORDS_ONLY'
    if spec.scope=='finite_integer_box':return 'DECLARED_FINITE_INTEGER_DOMAIN'
    if spec.scope=='restricted_root_zero_double_stars_not_GTC':return 'RESTRICTED_ROOT_ZERO_NOT_GTC'
    if spec.scope=='literal_certified_bank':return 'CONDITIONAL_ON_DECLARED_BANK_SEMANTICS'
    return 'LITERAL_MATHEMATICAL_STATEMENT_ONLY'


def result(state,method,**kw):return {'status':state,'method':method,**kw}
def compare(ok,method,**kw):return result('REFERENCE_AGREES' if ok else 'DISCREPANCY',method,**kw)


def raw_bank(b):return b['result'] if type(b) is dict and b.get('schema')==api.SCHEMA else b


def pattern_set(r):return set(r.get('global_patterns',r.get('patterns',[])))


def literal_formula(f,mask):
    if type(f) is bool:return f
    if type(f) is int:return bool(mask&(1<<f))
    op=f[0];xs=[literal_formula(a,mask) for a in f[1:]]
    if op=='and':return all(xs)
    if op=='or':return any(xs)
    if op=='not':return not xs[0]
    if op=='implies':return (not xs[0]) or xs[1]
    if op=='iff':return xs[0]==xs[1]
    if op=='xor':return xs[0]!=xs[1]
    raise ValueError('formula')


def independent_bank(kind,q,r,work):
    if r.get('status')!='COMPLETE':return result('NOT_COMPLETE_BANK','bank status'),None
    if kind=='divisibility':
        # Enumerate common arrangement boundary vertices only once.
        if q['variables']>3 or len(q['atoms'])>10:raise R.Budget('normalized valuation reference dimensions')
        local,glob,details=R.monomial_arrangement(q,cap=work)
        ok=local==set(r['local_patterns']) and glob==pattern_set(r)
        return compare(ok,'exact_rational_arrangement_vertices_and_meet_closure',local_patterns=len(local),global_patterns=len(glob),coverage='complete_literal_bank',**details),glob
    if kind=='modular':
        # Cap term evaluations as well as vectors to keep the local command bounded.
        szcap=max(1,work//max(1,sum(len(a['terms'])+1 for a in q['atoms'])))
        counts,sz=R.polynomial_full(q,szcap);ps=set(counts)
        return compare(ps==pattern_set(r),'complete_common_period_enumeration',assignments=sz,patterns=len(ps),coverage='complete_literal_bank'),ps
    # First attempt a complete independent reconstruction using row minors.
    # Fall back to a bounded prefix, explicitly marked, when the full budget fails.
    try:
        minima,details=R.complete_affine_minima(kind,q,cap=max(1,work//2))
    except R.Budget:
        pass
    else:
        actual={a['pattern']:a['modulus'] for a in r['minima']}
        ok=minima==actual and set(minima)==pattern_set(r)
        return compare(ok,'complete_determinantal_tail_and_prime_minimum_reference',coverage='complete_literal_bank_and_minimum_moduli',**details),set(minima)
    work=max(1,work//2)
    k=len(q['atoms'] if kind=='weighted' else q['forms']);d=q['variables']
    if k>8 or d>4:raise R.Budget('minor enumeration dimensions')
    desc=R.affine_descriptors(kind,q);mins={a['pattern']:a['modulus'] for a in r['minima']}
    if not mins:raise ValueError('empty parametric bank')
    per=max(1,3**k);bound=min(64,max(2,work//(2*per)))
    if 4*per>work:raise R.Budget('bounded affine count work')
    # Only claim checks actually performed. Large minima are skipped safely.
    prefix={};checks=0
    for m in range(2,bound+1):
        v=R.affine_counts(desc,m);checks+=len(v)
        for p,n in enumerate(v):
            if n:prefix.setdefault(p,m)
    missing=prefix!={p:m for p,m in mins.items() if m<=bound}
    bad=[];validated=0;skipped=0
    for p,m in mins.items():
        if m.bit_length()>512 or (validated+1)*per>work//2:skipped+=1;continue
        if not R.affine_counts(desc,m)[p]:bad.append(p)
        validated+=1
    return result('REFERENCE_PARTIAL' if not missing and not bad else 'DISCREPANCY','independent_bareiss_minors_and_inclusion_exclusion',coverage='bounded_minimum_prefix_not_universal_completeness',moduli_prefix=[2,bound],prefix_patterns=len(prefix),reported_minima_realized=validated,skipped_minima=skipped,pattern_counts=checks),None


def independent_discovery(k,patterns,r,work):
    # Entire candidate universe, direct set filtering (not legacy bitsets).
    if 2*k*3**(k-1)*max(1,len(patterns))*max(1,k)>work:raise R.Budget('implication enumeration')
    counts=Counter();minimal=0;stored=set()
    for j in range(k):
        ids=[i for i in range(k) if i!=j]
        for labels in product((-1,0,1),repeat=len(ids)):
            guards=[(i,y) for i,y in zip(ids,labels) if y!=-1]
            selected=[p for p in patterns if all(bool(p&(1<<i))==bool(y) for i,y in guards)]
            for y in (0,1):
                if not selected:counts['VACUOUS']+=1;continue
                if any(bool(p&(1<<j))!=bool(y) for p in selected):counts['REFUTED']+=1;continue
                counts['PROVED_NONVACUOUS']+=1
                if all(any(bool(p&(1<<j))!=bool(y) and all(bool(p&(1<<i))==bool(v) for ix,(i,v) in enumerate(guards) if ix!=drop) for p in patterns) for drop in range(len(guards))):
                    minimal+=1;stored.add((tuple(guards),(j,y),len(selected)))
    seen={(tuple(map(tuple,a['premise'])),tuple(a['target']),a['support_patterns']) for a in r['stored_minimal']}
    # The native verifier separately checks enumeration order and all witnesses.
    ok=dict(counts)==r['counts'] and minimal==r['minimal_count'] and sum(counts.values())==r['candidate_count'] and len(seen)==len(r['stored_minimal']) and seen<=stored and len(seen)==min(minimal,r['max_laws'])
    return compare(ok,'independent_ternary_literal_enumeration',coverage='classification_relative_to_reference_bank',candidates=sum(counts.values()),minimal_nonvacuous=minimal)


def direct_valuation(q,r):
    d=q['variables'];ps=q['premises'];g=q['goal'];st=r['status'];vac=any(all(x==0 for x in p[:-1]) for p in ps)
    if st=='PROVED_VACUOUS_DIVISIBILITY':return vac
    if vac:return False
    if st=='REFUTED_UNIVERSAL_DIVISIBILITY':
        v=r['valuation'];u,t=v[:-1],v[-1]
        return len(u)==d and t>=1 and all(x>=0 for x in u) and all(sum(a*x for a,x in zip(p[:-1],u))>=p[-1]*t for p in ps) and sum(a*x for a,x in zip(g[:-1],u))<g[-1]*t
    if st=='PROVED_ALL_MODULI':
        inequalities=[([int(i==j) for j in range(d+1)],int(i==d)) for i in range(d+1)]
        inequalities += [(p[:-1]+[-p[-1]],0) for p in ps]
        inequalities += [([-x for x in g[:-1]]+[g[-1]],1)]
        weights=r['weights']
        return len(weights)==len(inequalities) and all(type(w) is int and w>=0 for w in weights) and all(sum(w*a[j] for w,(a,b) in zip(weights,inequalities))==0 for j in range(d+1)) and sum(w*b for w,(a,b) in zip(weights,inequalities))>0
    return False


def direct_sharp(q,r):
    ps=q['premises'];c=q['product'];d=q['variables'];vac=any(not any(p[:-1]) for p in ps)
    if r['status']=='VACUOUS_PREMISES':return vac
    if r['status']!='SHARP' or vac:return False
    u=[Fraction(*x) for x in r['primal']];v=[Fraction(*x) for x in r['dual']];opt=Fraction(*r['optimal_rational']);s=r['sharpness_valuation'];t=s[-1]
    return (len(u)==d and len(v)==len(ps) and all(x>=0 for x in u+v) and
            all(sum(x*y for x,y in zip(p[:-1],u))>=p[-1] for p in ps) and
            all(sum(p[j]*z for p,z in zip(ps,v))<=c[j] for j in range(d)) and
            sum(x*y for x,y in zip(c,u))==opt==sum(p[-1]*z for p,z in zip(ps,v)) and r['integer_exponent']==math.floor(opt) and
            len(s)==d+1 and t>0 and all(x>=0 for x in s) and all(sum(x*y for x,y in zip(p[:-1],s[:-1]))>=p[-1]*t for p in ps) and sum(x*y for x,y in zip(c,s[:-1]))==opt*t)


def direct_threshold(q,r):
    # Independent monomial ordering: lexicographic combinations of variable indices.
    from itertools import combinations_with_replacement
    rows=q['rows'];k=len(rows[0])-1;bs=[v for n in range(1,q['degree']+1) for v in combinations_with_replacement(range(k),n)]
    vals=[[math.prod(row[i] for i in e) for e in bs] for row in rows]
    if r['status']=='FINITE_SEPARATOR':return all((2*row[-1]-1)*(sum(a*b for a,b in zip(r['coefficients'],v))+r['bias'])>0 for row,v in zip(rows,vals))
    if r['status']=='REFUTED_POLYNOMIAL_THRESHOLD_CLASS':
        weights=[(i,Fraction(*w)) for i,w in r['weights']]
        return all(w>0 for i,w in weights) and all(sum(w for i,w in weights if rows[i][-1]==y)==1 for y in (0,1)) and all(sum((2*rows[i][-1]-1)*w*vals[i][j] for i,w in weights)==0 for j in range(len(bs)))
    return False


def crt_components_audit(q,r,cap):
    """Check local certificate semantics independently of historical setup/search.
    UNKNOWN local entries make no mathematical assertion. An UNSAT check is
    complete only after its local residue domain has actually been exhausted.
    """
    w=R.Work(cap);atoms=[*q['guards'],q['target']];locals_by_prime={};goals={}
    for i,g in enumerate(atoms):
        for p,e in R.factor_positive(g[2],w).items():
            a=[g[0],g[1],p**e,g[3]%(p**e)];locals_by_prime.setdefault(p,[]).append((i,a))
            if i==len(atoms)-1:goals[p]=a
    expected={}
    for p,entries in locals_by_prime.items():
        # Connected components of the incidence graph, using adjacency closure.
        edges=[set(a[0][1:]) for _,a in entries];remaining=set().union(*edges)
        while remaining:
            ids={min(remaining)}
            while True:
                new=ids|set().union(*(e for e in edges if ids&e))
                if new==ids:break
                ids=new
            remaining-=ids;vs=sorted(ids);local=[(i,a) for i,a in entries if set(a[0][1:])<=ids];guards=[a for i,a in local if i<len(atoms)-1];target=next((a for i,a in local if i==len(atoms)-1),None);ranges=[max(a[2] for _,a in local if i in a[0][1:]) for i in vs];expected[p,tuple(vs)]=(ranges,guards,target)
    issues=[];skipped=[];seen=set()
    for c in r['components']:
        try:
            key=(c['prime'],tuple(c['variables']));ranges,gs,t=expected[key]
            if key in seen or c['ranges']!=ranges or c['has_target'] is not (t is not None):raise ValueError('component geometry')
            seen.add(key);possible=c['possible'];witnesses=c['witnesses'];wanted={'0','1'} if t else {'1'}
            if set(possible)!=wanted or any(v not in ('SAT','UNSAT','UNKNOWN') for v in possible.values()) or set(witnesses)!={y for y,v in possible.items() if v=='SAT'}:raise ValueError('component statuses')
            if type(c['exhausted']) is not bool or any(v=='UNSAT' for v in possible.values()) and not c['exhausted']:raise ValueError('component exhaustion')
            row=[0]*(max(key[1])+1)
            for y,ds in witnesses.items():
                if type(ds) is not list or len(ds)!=len(ranges) or any(type(v) is not int or not 0<=v<b for v,b in zip(ds,ranges)):raise ValueError('component witness range')
                for i,v in zip(key[1],ds):row[i]=v
                if not all(R.crt_atom(g,row) for g in gs) or (t is not None and str(int(R.crt_atom(t,row)))!=y):raise ValueError('component witness')
            unsat={y for y,v in possible.items() if v=='UNSAT'}
            if unsat:
                cost=math.prod(ranges)*max(1,len(gs)+int(t is not None))
                if w.used+cost>cap:skipped.append('CRT local UNSAT table exceeds reference budget');continue
                w.spend(cost)
                for ds in product(*(range(b) for b in ranges)):
                    for i,v in zip(key[1],ds):row[i]=v
                    if all(R.crt_atom(g,row) for g in gs) and (str(int(R.crt_atom(t,row))) if t else '1') in unsat:raise ValueError('component false UNSAT')
        except (ValueError,TypeError,KeyError,IndexError):issues.append('crt.component_semantics')
    if set(expected)!=seen:issues.append('crt.component_coverage')
    return sorted(set(issues)),sorted(set(skipped))


def check_native_fields(mode,q,r,work):
    # Some historical verifiers deliberately prove only the mathematical core.
    # Never present unchecked telemetry as certified. Check cheap descriptive
    # fields which can change the interpretation. Other counters remain untrusted.
    issues=[]
    if mode=='observe':
        if r.get('scope')!='literal finite records; collisions refute every function on listed observables':issues.append('observe.scope')
        t=q['features'].index(q['target']);n=sum(row[t]==1 for row in q['rows'])
        if r.get('opposite_pairs')!=n*(len(q['rows'])-n):issues.append('observe.opposite_pairs')
    if mode=='modular':
        ps=r.get('parts',[])
        if r.get('examined')!=sum(p['examined'] for p in ps) or type(r.get('cap')) is not int or not 0<=r['examined']<=r['cap']:issues.append('modular.examined_or_cap')
        # Combining each component requires exactly one attempted pair per
        # previously retained pattern and local pattern, for complete banks.
        if r.get('status')=='COMPLETE':
            models={(1<<len(q['atoms']))-1};ops=0
            for p in ps:
                local={m for m,_ in p['patterns']};ops+=len(models)*len(local)
                if ops>work:raise R.Budget('descriptive combination check budget')
                models={a&b for a in models for b in local}
            if r.get('combine_operations')!=ops:issues.append('modular.combine_operations')
    if mode=='crt':
        atoms=[*q['guards'],q['target']];ids={i for a in atoms for i in a[0][1:]}
        if r.get('schema')!='rf.m281.crt.v1':issues.append('crt.schema')
        if r.get('old_grid')!=math.lcm(*(a[2] for a in atoms))**len(ids):issues.append('crt.old_grid')
        cs=r.get('components')
        if type(cs) is not list or not cs or any(type(p) is not dict or type(p.get('nodes')) is not int or p['nodes']<0 for p in cs):issues.append('crt.components')
        elif type(r.get('cap')) is not int or type(r.get('nodes')) is not int or r['nodes']!=sum(p['nodes'] for p in cs) or not 0<=r['nodes']<=r['cap']:issues.append('crt.nodes_or_cap')
    return issues


def reference(mode,q,r,bank,kind,work):
    if mode=='crt':
        y=q['truth'];st=r['status'];atoms=[*q['guards'],q['target']];ids=sorted({i for a in atoms for i in a[0][1:]})
        if st=='REFUTED_INTEGER_SEQUENT':
            w=r['witness'];row=[0]*(max(ids)+1)
            for i in ids:row[i]=w[str(i)]
            if not all(R.crt_atom(g,row) for g in q['guards']) or R.crt_atom(q['target'],row)==bool(y):return compare(False,'direct_integer_counterexample')
            try:ref=R.crt_full(q['guards'],q['target'],y,max(1,work//len(atoms)))
            except R.Budget:return compare(True,'direct_integer_counterexample',coverage='exact_refutation_only')
            return compare(ref['status']==st,'complete_common_period_enumeration',coverage='literal_integer_sequent',assignments=ref['assignments'],premise_support=ref['good']+ref['bad'])
        ref=R.crt_full(q['guards'],q['target'],y,max(1,work//len(atoms)))
        ok=ref['status']==st or (st=='PROVED_PREMISE_UNKNOWN' and ref['status'].startswith('PROVED'))
        return compare(ok,'complete_common_period_enumeration',coverage='literal_integer_sequent',assignments=ref['assignments'],premise_support=ref['good']+ref['bad'],reference_classification=ref['status'])
    if mode in ('divisibility','modular','linear','affine','weighted'):return independent_bank(mode,q,r,work)[0]
    if mode=='observe':
        k=len(q['features'])-1
        if (1<<k)*len(q['rows'])*max(1,k)>work:raise R.Budget('observation reference domain')
        bad,good=R.observed_subsets(q)
        covered=set()
        for c in r['maximal_collisions']:
            m=c['mask'];u=m
            while True:
                covered.add(u)
                if u==0:break
                u=(u-1)&m
        ok=(covered==bad and r['minimal_finite_distinguishers']==good) if r['complete'] else covered<=bad
        return result('REFERENCE_AGREES' if ok and r['complete'] else 'REFERENCE_PARTIAL' if ok else 'DISCREPANCY','direct_grouping_for_each_observable_subset',coverage='declared_records_only',subsets=1<<k,refuted_subsets=len(bad),complete_claim=r['complete'])
    if mode=='alternation':
        rs=q['records'];changes=sum(a[1]!=b[1] for a,b in zip(rs,rs[1:]));return compare(0<=r['minimum_degree']<=changes,'direct_alternation_count',coverage='lower_bound_only',full_alternations=changes)
    if mode=='valuation':return compare(direct_valuation(q,r),'direct_farkas_or_integer_valuation_witness',coverage='literal_monomial_implication')
    if mode=='sharp':return compare(direct_sharp(q,r),'exact_primal_dual_weak_duality_and_sharpness',coverage='literal_monomial_exponent')
    if mode=='threshold':return compare(direct_threshold(q,r),'direct_separator_or_convex_hull_certificate',coverage='declared_records_only')
    if mode=='prime':
        n=q['prime'];bound=math.isqrt(n)
        if bound>work:
            w=R.Work(work);return compare(R.lucas_order(n,r,w),'independent_bottom_up_element_order_certificate',coverage='literal_primality',work_used=w.used)
        return compare(n>=2 and all(n%i for i in range(2,bound+1)),'complete_trial_division',coverage='literal_primality',divisors_checked=max(0,bound-1))
    if mode in ('rooted-hunt','rooted-bank','hybrid','hybrid-padic'):
        ok,details=R.rooted_collision(mode,q,r,work);return compare(ok,'independent_observation_and_restricted_tree_collision',**details)
    if mode=='asymptotic':
        ok,details=R.asymptotic_reference(q,r,work);return compare(ok,'complete_residues_and_newton_interpolation',**details)
    if mode=='gtc-dataset':
        n=q.get('max_a',32);w=R.Work(work);counts={};rows=[]
        for m in range(4,2*n+3):counts[m]=R.t6_counts(m,R.direct_divisors(m,w))
        for a in range(1,n+1):
            for b in range(a,n+1):
                w.spend();m=a+b+2;rows.append([a,b,m,b-a,math.gcd(a,b),math.gcd(a,m),math.gcd(b,m),int(all(m%d for d in range(2,math.isqrt(m)+1))),int(counts[m](a) or counts[m](b))])
        ok=rows==r['rows'] and r['features']==['a','b','m','gap','gcd_ab','gcd_am','gcd_bm','prime_m','root_zero'] and r['target']=='root_zero' and r['limit']==q.get('limit',50000)
        return compare(ok,'direct_divisor_interval_classification_and_feature_recalculation',coverage='restricted_dataset_conditional_on_T6_not_GTC',rows=len(rows))
    if mode=='rooted-factor':
        ok,details=R.rooted_factor_reference(q,r,work);return compare(ok,'independent_factorization_divisor_interval_and_label_check',**details)
    if mode in ('campaign','refine','box'):
        if mode=='box':
            req,used=R.box_records(q,work);ok,details=R.finite_campaign_check(req,r['campaign'],max(1,work-used))
        elif mode=='refine':ok,details=R.finite_campaign_check(q['request'],r,work,refinement=q['base'])
        else:ok,details=R.finite_campaign_check(q,r,work)
        return compare(ok,'direct_record_sets_and_literal_evaluation',**details)
    if mode in ('freeze','audit'):
        if mode=='freeze':ok,details=R.finite_frozen_check(q,r,work)
        else:ok,details=R.finite_frozen_check(q['training'],q['frozen'],work,q['challenge'],r)
        return compare(ok,'direct_training_and_challenge_record_evaluation',**details)
    if mode=='periodic':
        used=0;checked=0;skipped=0;unknown=0
        for z in r['results']:
            if z['status'].startswith('UNKNOWN'):unknown+=1;continue
            law=q['frozen']['laws'][z['law']];gs=law['guards'];t=q['target'];n=len(gs)+1
            try:ref=R.crt_full(gs,t,law['target'],max(0,(work-used)//n))
            except R.Budget:skipped+=1;continue
            used+=ref['assignments']*n;checked+=1
            if ref['status']!=z['status'] or z['status'].startswith('PROVED') and ref['good']!=z['support']:return compare(False,'independent_common_period_per_sequent',law=z['law'])
        return result('REFERENCE_AGREES' if checked and not skipped and not unknown else 'REFERENCE_PARTIAL','independent_common_period_per_sequent',checked=checked,skipped_reference_budget=skipped,unresolved_native=unknown,coverage='literal_sequents_only',work_used=used)
    if mode=='ranked':
        req=q['request'];k=len(req['atoms'] if kind in ('weighted','divisibility') else req['forms'])
        if kind=='divisibility':costs,ranks,details=R.monomial_minima(req,max(1,work//2))
        else:costs,ranks,details=R.complete_affine_minima(kind,req,max(1,work//2),return_ranks=True)
        summary,top,topr,used=R.rank_summary(k,costs,ranks,max(1,work-details['work_used']))
        ok=all(r.get(a)==b for a,b in summary.items())
        def scores(rows,prime=False):
            out=[]
            for x in rows:
                j,y=x['target'];gs=x['premise'];bad=[p for p in costs if bool(p&(1<<j))!=bool(y) and all(bool(p&(1<<i))==bool(v) for i,v in gs)]
                if not bad:return None
                c=min(costs[p] for p in bad);n=min(ranks[p] for p in bad)
                if (c,n)!=(x['minimum_modulus'],x['minimum_distinct_primes']) or x['counterpattern'] not in bad or costs[x['counterpattern']]!=c or x['prime_counterpattern'] not in bad or ranks[x['prime_counterpattern']]!=n:return None
                ds=[];dr=[]
                for t in range(len(gs)):
                    bs=[p for p in costs if bool(p&(1<<j))!=bool(y) and all(t==i or bool(p&(1<<a))==bool(v) for i,(a,v) in enumerate(gs))];ds.append(min(costs[p] for p in bs));dr.append(min(ranks[p] for p in bs))
                if ds!=x['drop_moduli'] or dr!=x['drop_prime_ranks'] or not all(a<n if prime else a<c for a in (dr if prime else ds)):return None
                out.append((n,-len(gs),c) if prime else (c,-len(gs),n))
            return out
        ok=ok and scores(r['largest_minimum_moduli'])==top[:r['top']] and scores(r['most_prime_factors'],True)==topr[:r['top']]
        return compare(ok,'independent_exact_minima_and_ternary_projection_costs',coverage='rankings_by_exact_moduli_and_prime_counts_not_novelty',candidates=2*k*3**(k-1),work_used=details['work_used']+used)
    if mode=='ideal':
        ok,details=R.ideal_identity_check(q,r,work);return compare(ok,'independent_sparse_polynomial_expansion_and_prime_coverage',**details)
    if mode in ('prove','prove-batch'):
        entries=[r] if mode=='prove' else r['results'];checks=[]
        for e in entries:
            if e['arithmetic_verified'] is not True:
                checks.append(result('NOT_COMPLETE_CERTIFICATE','unresolved linear entry'));continue
            try:ok,details=R.linear_tree_check(e,max(1,work//max(1,len(entries))));checks.append(compare(ok,'direct_integer_cut_tree_semantics',**details))
            except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','linear tree'))
        return result('DISCREPANCY' if any(x['status']=='DISCREPANCY' for x in checks) else 'REFERENCE_AGREES' if checks and all(x['status']=='REFERENCE_AGREES' for x in checks) else 'REFERENCE_PARTIAL','linear_entries',checks=checks,coverage='literal_rows_not_feature_translation')
    if mode in ('minimum-modulus','smallest-counterexample','gaps'):
        req=q['request'] if mode=='smallest-counterexample' else q
        mins,ranks,details=R.monomial_minima(req,work)
        if mode=='minimum-modulus':ok=mins=={x['pattern']:x['modulus'] for x in r['minima']}
        elif mode=='smallest-counterexample':
            bad=[(m,p) for p,m in mins.items() if not literal_formula(q['formula'],p)]
            ok=r['status']=='PROVED_UNIVERSAL_BOOLEAN_DIVISIBILITY' if not bad else r['status']=='MINIMUM_COUNTEREXAMPLE_MODULUS' and r['witness']['modulus']==min(bad)[0] and r['witness']['pattern'] in {p for m,p in bad if m==min(bad)[0]}
        else:
            k=len(req['atoms']);ps=set(mins);local={m for m,n in ranks.items() if n==1};cs=Counter();rk=Counter()
            if 2*k*3**(k-1)*max(1,len(ps))*k>work:raise R.Budget('gap enumeration')
            for j in range(k):
                ids=[i for i in range(k) if i!=j]
                for ys in product((-1,0,1),repeat=k-1):
                    selected={p for p in ps if all(y<0 or bool(p&(1<<i))==bool(y) for i,y in zip(ids,ys))}
                    for y in (0,1):
                        bad={p for p in selected if bool(p&(1<<j))!=bool(y)}
                        if not bad:continue
                        if bad&local:cs['REFUTABLE_BY_PRIME_POWER']+=1;continue
                        cs['LOCAL_TRUE_GLOBAL_FALSE' if selected&local else 'LOCAL_VACUOUS_GLOBAL_FALSE']+=1;rk[min(ranks[p] for p in bad)]+=1
            ok=dict(cs)==r['counts'] and {str(k):v for k,v in Counter(ranks.values()).items()}==r['global_patterns_by_minimum_primes'] and {str(k):v for k,v in rk.items()}==r['gap_laws_by_minimum_primes']
        return compare(ok,'complete_arrangement_fixed_integer_layers_and_prime_products',coverage='literal_monomial_minimality',**details)
    if mode in ('decide','discover','concept','basis','pipeline'):
        if mode=='pipeline':kind=q['kind'];req=q['request'];b=r['bank']
        elif mode in ('decide','concept'):req=q['request'];b=raw_bank(bank)
        else:req=q;b=raw_bank(bank)
        a,ps=independent_bank(kind,req,b,work)
        if a['status']!='REFERENCE_AGREES' or ps is None:return a
        k=len(req['atoms'] if kind in ('divisibility','modular','weighted') else req['forms']);checks=[a]
        def decision(f,z):
            wrong=[p for p in ps if not literal_formula(f,p)];expected=bool(wrong)
            actual=z['status'].startswith(('REFUTED','MINIMUM_COUNTEREXAMPLE'))
            valid=z['status'].startswith(('PROVED','REFUTED','MINIMUM_COUNTEREXAMPLE')) and expected==actual
            return compare(valid,'independent_formula_evaluation',coverage='reference_bank',refuting_patterns=len(wrong))
        if mode=='decide':checks.append(decision(q['formula'],r))
        elif mode=='discover':checks.append(independent_discovery(k,ps,r,work))
        elif mode=='basis':
            ok,details=R.basis_reference(k,ps,r,work);checks.append(compare(ok,'independent_ternary_marginals_and_necessity',**details))
        elif mode=='concept':
            ok,details=R.concept_reference(ps,q['target'],q['features'],r,work);checks.append(compare(ok,'independent_cube_enumeration_and_forward_cover',**details))
        else:
            checks.extend(decision(f,z) for f,z in zip(q['queries'],r['queries']))
            if r['discovery'] is not None:
                try:checks.append(independent_discovery(k,ps,r['discovery'],work))
                except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','implication enumeration'))
            if r['basis'] is not None:
                try:ok,details=R.basis_reference(k,ps,r['basis'],work);checks.append(compare(ok,'independent_ternary_marginals_and_necessity',**details))
                except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','basis'))
            for t,z in zip(q.get('concepts',[]),r['concepts']):
                try:ok,details=R.concept_reference(ps,t['target'],t['features'],z,work);checks.append(compare(ok,'independent_cube_enumeration_and_forward_cover',**details))
                except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','concept'))
            if r['ranked'] is not None:
                try:checks.append(reference('ranked',{'request':req},r['ranked'],None,kind,work))
                except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','ranked'))
            if r['minimum_moduli'] is not None:
                try:
                    mins,ranks,details=R.monomial_minima(req,work);checks.append(compare(mins=={a['pattern']:a['modulus'] for a in r['minimum_moduli']['minima']},'independent_minimum_moduli',**details))
                    for f,z in zip(q['queries'],r['queries']):
                        wrong=[m for p,m in mins.items() if not literal_formula(f,p)]
                        if wrong:checks.append(compare(z['witness']['modulus']==min(wrong),'independent_query_minimum_modulus'))
                except R.Budget:checks.append(result('UNKNOWN_REFERENCE_BUDGET','minimum_moduli'))
            if r.get('skipped'):checks.append(result('NOT_INDEPENDENTLY_CHECKED','skipped pipeline outputs'))
        return result('DISCREPANCY' if any(x['status']=='DISCREPANCY' for x in checks) else 'REFERENCE_PARTIAL' if any(x['status']!='REFERENCE_AGREES' for x in checks) else 'REFERENCE_AGREES','composite_reference_checks',coverage='only_listed_subchecks',checks=checks)
    return result('NO_INDEPENDENT_REFERENCE_FOR_MODE','native_replay_only')


def local_audit(mode,q,r,bank,kind,work):
    issues=[];skipped=[]
    try:
        issues=check_native_fields(mode,q,r,work)
        if mode=='crt' and type(r.get('components')) is list and not issues:
            extra,skip=crt_components_audit(q,r,work);issues.extend(extra);skipped.extend(skip)
    except R.Budget:skipped.append('descriptive field work budget')
    try:z=reference(mode,q,r,bank,kind,work)
    except R.Budget as e:z=result('UNKNOWN_REFERENCE_BUDGET',str(e))
    except (ValueError,TypeError,KeyError,IndexError,ArithmeticError,RecursionError) as e:z=result('REFERENCE_ERROR',type(e).__name__)
    if skipped and z['status']=='REFERENCE_AGREES':z=result('REFERENCE_PARTIAL','descriptive check budget',checks=[z])
    return {'issues':issues,'skipped':skipped,'reference':z}


def invoke_reference(mode,q,r,bank,kind,work,seconds,memory):
    # The independent code is snapshotted separately from the native worker.
    # Hashes identify the local source; they are not signatures.
    start=time.monotonic();files=integrity.interface_files()
    for n in ('science.py','scientific_reference.py','_science_worker.py'):
        files[n]=wire.regular_bytes(integrity.HERE/n,integrity.MAX_FILE,require_single_link=False)
    fingerprint=wire.digest({n:hashlib.sha256(b).hexdigest() for n,b in files.items()})
    def failed(status):return {'issues':[],'skipped':['reference worker incomplete'],'reference':result(status,'isolated_reference_worker'),'resource_caps':[],'source_sha256':fingerprint}
    env={k:os.environ[k] for k in ('SYSTEMROOT','WINDIR','TEMP','TMP') if k in os.environ}
    if os.name!='nt':env['LC_ALL']='C.UTF-8'
    with tempfile.TemporaryDirectory(prefix='rf_science_') as td:
        p=Path(td);src=p/'wrapper'/'researchforge_math';src.mkdir(parents=True)
        for n,b in files.items():wire.exclusive_write(src/n,b)
        for n,v in [('request',q),('report',r),('bank',bank),('job',{'mode':mode,'kind':kind,'work':work})]:
            wire.exclusive_write(p/(n+'.json'),wire.bounded_encode(v,report=n in ('report','bank')))
        left=seconds-(time.monotonic()-start)
        if left<=0:return failed('UNKNOWN_REFERENCE_TIMEOUT')
        out=p/'stdout';err=p/'stderr';cap=4*1024*1024
        try:
            with out.open('wb') as fo,err.open('wb') as fe:
                child=subprocess.run([sys.executable,'-I','-S','-B',str(src/'_science_worker.py'),str(p),str(left),str(memory),str(cap)],cwd=td,env=env,stdout=fo,stderr=fe,timeout=left,check=False)
        except subprocess.TimeoutExpired:return failed('UNKNOWN_REFERENCE_TIMEOUT')
        if child.returncode:return failed('UNKNOWN_REFERENCE_WORKER_FAILURE')
        try:
            z=wire.decode(wire.regular_bytes(out,cap),report=True)
            if type(z) is not dict or set(z)!={'issues','skipped','reference','resource_caps'} or type(z['reference']) is not dict or type(z['reference'].get('status')) is not str or any(type(z[k]) is not list for k in ('issues','skipped','resource_caps')):raise ValueError('worker envelope')
            return {**z,'source_sha256':fingerprint}
        except (ValueError,TypeError,OSError,UnicodeError,RecursionError):return failed('UNKNOWN_REFERENCE_INVALID_OUTPUT')


def audit(request,report,*,bank=None,max_work=200000,seconds=30,memory_mib=768):
    if type(max_work) is not int or not 1<=max_work<=MAX_WORK:raise ValueError('reference work budget')
    v=api.verify(request,report,bank=bank,seconds=seconds,memory_mib=memory_mib)
    base={'schema':SCHEMA,'native_replay':v,'reference_work_budget':max_work,'kernel_checked':False,'authorship_or_original_problem_translation_checked':False,'all_telemetry_verified':False}
    if v.get('verified') is not True:return {**base,'status':'NO_VERIFIED_CERTIFICATE','reference':result('NOT_RUN','native_replay_failed')}
    mode=report['mode'];r=report['result'];base.update(mode=mode,claim_scope=claims_scope(mode),literal_status=report['status'],request_sha256=report['request_sha256'],result_sha256=report['result_sha256'])
    z=invoke_reference(mode,request,r,bank,report['kind'],max_work,seconds,memory_mib)
    ref=z['reference'];issues=z['issues']
    state='SCIENTIFIC_DISCREPANCY' if ref['status']=='DISCREPANCY' else 'UNTRUSTED_DESCRIPTIVE_FIELDS' if issues else 'AUDIT_AVAILABLE'
    return {**base,'status':state,'descriptive_field_issues':issues,'descriptive_checks_skipped':z['skipped'],'reference':ref,'reference_resource_caps':z['resource_caps'],'reference_source_sha256':z['source_sha256'],'seconds_per_stage':seconds,'memory_mib_per_worker':memory_mib}


def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math science',description='Native replay plus a bounded independent scientific reference check (not Lean).')
    from pathlib import Path
    p.add_argument('request',type=Path);p.add_argument('report',type=Path);p.add_argument('--bank',type=Path);p.add_argument('--max-work',type=int,default=200000);p.add_argument('--seconds',type=float,default=30);p.add_argument('--memory-mib',type=int,default=768);p.add_argument('--output',type=Path);a=p.parse_args(argv)
    try:
        q=wire.load(a.request);r=wire.load(a.report,report=True);b=wire.load(a.bank,report=True) if a.bank else None
        z=audit(q,r,bank=b,max_work=a.max_work,seconds=a.seconds,memory_mib=a.memory_mib);out=wire.bounded_encode(z,report=True)+b'\n'
        if a.output:wire.exclusive_write(a.output,out)
        else:print(out.decode(),end='')
        return 0 if z['status']=='AUDIT_AVAILABLE' and z['reference']['status']=='REFERENCE_AGREES' else 3 if z['status']=='AUDIT_AVAILABLE' else 2
    except (OSError,ValueError,TypeError,KeyError,UnicodeError) as e:print('Invalid scientific audit input: '+type(e).__name__);return 2
if __name__=='__main__':raise SystemExit(main())
