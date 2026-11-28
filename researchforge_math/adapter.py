"""Adapters used only by the isolated, hash-pinned engine worker.

The historical mathematical files are not edited. A complete input bank is
verified before downstream analysis; generated Lean source is never executed.
"""
from __future__ import annotations
from .registry import MODES, BANK_KINDS, DIV_ONLY
from .wire import encode, digest


def fields(q, required, optional=()):
    if type(q) is not dict or not set(required)<=set(q) or not set(q)<=set(required)|set(optional):
        raise ValueError('unexpected or missing request fields')


def as_json(v):
    # Legacy solvers may return tuples. Match their original JSON representation.
    import json
    return json.loads(encode(v).decode('utf-8'))


def same(a,b):
    """JSON equality with strict Boolean/integer distinction, preserving key order."""
    return encode(as_json(a))==encode(as_json(b))


def semantic_same(a,b):
    """Compare reports with unordered objects; arrays and number types remain exact."""
    import json
    def norm(x):return json.dumps(x,sort_keys=True,ensure_ascii=False,allow_nan=False,separators=(',',':'))
    return norm(a)==norm(b)


def checked_bank(mode, q, bank, kind):
    from tools_m281 import pipeline
    if kind not in BANK_KINDS or (mode in DIV_ONLY and kind!='divisibility') or (mode=='ranked' and kind=='modular'):
        raise ValueError('unsupported bank kind for operation')
    request=q['request'] if mode in {'concept','decide','ranked','smallest-counterexample'} else q
    if type(bank) is not dict or bank.get('status')!='COMPLETE' or pipeline.bank_verify(kind,request,bank) is not True:
        raise ValueError('complete verified bank required')
    if mode=='smallest-counterexample' or (mode=='ranked' and kind=='divisibility'):
        from tools_m281 import prime_layers
        if type(q.get('minimum_report')) is not dict or prime_layers.verify(request,bank,q['minimum_report']) is not True:
            raise ValueError('complete minimum-modulus report required')


def check_rooted_hunt(q,r):
    if type(q) is not dict or set(q)-{'start','stop'}:
        return False
    a=q.get('start',424);b=q.get('stop',800)
    return type(a) is int and type(b) is int and 4<=a<=b<=2048 and type(r.get('m')) is int and a<=r['m']<=b


def m281(mode,q,bank,kind,cap,seconds,report):
    import rf_m281
    spec=MODES[mode]
    if mode in ('lean-crt','lean-ideal'):
        if type(q) is not list:raise ValueError('Lean export expects an array of records')
    elif type(q) is not dict:
        raise ValueError('request object required')
    if spec.bank=='required':checked_bank(mode,q,bank,kind)
    if mode=='rooted-hunt':
        if set(q)-{'start','stop'}:raise ValueError('rooted hunt fields')
        if report is not None and not check_rooted_hunt(q,report):return False
    if report is not None and spec.verifier=='export':
        text=rf_m281.dispatch(mode,q,bank,kind=kind,cap=cap,seconds=seconds)
        return semantic_same(report,{'status':'GENERATED_LEAN_SOURCE_NOT_CHECKED','language':'lean4','source':text})
    if mode=='discover' and report is not None:
        # Bind the number of retained laws to the request's selected cap.
        if report.get('max_laws')!=(cap or 10000):return False
    if mode=='ranked' and report is not None and report.get('top')!=q.get('top',50):return False
    out=rf_m281.dispatch(mode,q,bank,report,kind=kind,cap=cap,seconds=seconds)
    if spec.verifier=='export':
        if type(out) is not str:raise ValueError('invalid Lean source export')
        return {'status':'GENERATED_LEAN_SOURCE_NOT_CHECKED','language':'lean4','source':out}
    return out


def check_linear_result(s, r, *, allow_unknown=False):
    """Replay an original M277 proof or witness, not the search that found it."""
    from tools_m277 import cuts
    if type(r) is not dict or set(r)!={'scope','sequent','result','arithmetic_verified','lean_checked'}:
        return False
    if r['scope']!='literal_integer_sequent_only' or not semantic_same(r['sequent'],s) or r['lean_checked'] is not False:
        return False
    z=r['result']
    if type(z) is not dict:return False
    if z.get('status')=='UNKNOWN':
        # Unknown is only a well-formed unproved slot in a batch, not a proof.
        return (allow_unknown and r['arithmetic_verified'] is False and
                semantic_same(z,{**cuts.meta(s),'status':'UNKNOWN','reason':'SEARCH_OR_RESOURCE_LIMIT'}))
    return r['arithmetic_verified'] is True and cuts.verify(s,z) is True


def replay_linear(mode,q,report):
    from tools_m279 import campaign,proof
    req,base,domain,target=(q[k] for k in ('request','campaign','domain','target'))
    if campaign.verify(req,base) is not True:return False
    if mode=='prove':
        s=proof.sequent(req,base,q['law'],domain,target,_replay=False)
        return check_linear_result(s,report)
    limit=q['limit']
    if type(limit) is not int or not 1<=limit<=100:return False
    if type(report) is not dict or set(report)!={'scope','eligible','attempted','results'} or report['scope']!='literal_integer_sequents_only':return False
    names,rows,t,opt=campaign.parse(req);atoms=campaign.atom_bank(len(names),t,opt)
    ids=[i for i,l in enumerate(base['laws']) if l['status']=='SURVIVES_CORPUS' and all(atoms[g][0]=='ge' for g in l['guards'])]
    ids.sort(key=lambda i:(-base['laws'][i]['support'],len(base['laws'][i]['guards']),i))
    if type(report['eligible']) is not int or report['eligible']!=len(ids) or type(report['attempted']) is not int or report['attempted']!=min(limit,len(ids)):return False
    out=report['results']
    if type(out) is not list or len(out)!=report['attempted']:return False
    for index,item in zip(ids[:limit],out):
        if type(item) is not dict or type(item.get('law')) is not int or item['law']!=index:return False
        s=proof.sequent(req,base,index,domain,target,_replay=False)
        if not check_linear_result(s,{k:v for k,v in item.items() if k!='law'},allow_unknown=True):return False
    return True


def m279(mode,q,report):
    from tools_m279 import campaign,gtc,box,refine,proof
    if mode=='campaign':return campaign.run(q) if report is None else campaign.verify(q,report)
    if mode=='box':return box.run(q) if report is None else box.verify(q,report)
    if mode=='gtc-dataset':
        fields(q,(),('max_a','limit'))
        data=gtc.dataset(q.get('max_a',32),q.get('limit',50000))
        # Also validate limit and schema rather than exporting malformed data.
        campaign.parse(data)
        return data if report is None else semantic_same(report,data)
    if mode=='refine':
        fields(q,('request','base'),('max_parents','max_new','per_parent'))
        args=(q['request'],q['base']);params=[q.get('max_parents',100),q.get('max_new',5000),q.get('per_parent',40)]
        return refine.run(*args,*params) if report is None else report.get('limits')==params and refine.verify(*args,report)
    fields(q,('request','campaign','domain','target', 'law' if mode=='prove' else 'limit'))
    # The historical formal=True bridge depends on an excluded runtime. It is
    # intentionally not exposed; M281's separate exporters generate Lean source.
    if report is not None:return replay_linear(mode,q,report)
    if mode=='prove':
        out=proof.run(q['request'],q['campaign'],q['law'],q['domain'],q['target'],False)
    else:
        out=proof.batch(q['request'],q['campaign'],q['domain'],q['target'],q['limit'],False)
    return out if report is None else semantic_same(out,report)


def m280(mode,q,report):
    import rf_m280 as M
    import rf_m280_periodic as P
    from tools_m279 import campaign as C
    if mode=='freeze':
        if report is None:return M.freeze(q)
        return C.digest(M.propose(q,scalar=True))==C.digest(report)
    if mode=='audit':
        fields(q,('training','challenge','frozen'))
        t,c,f=(q[k] for k in ('training','challenge','frozen'))
        if report is not None:return M.verify(t,c,f,report)
        if C.digest(M.propose(t,scalar=True))!=C.digest(f):raise ValueError('frozen report does not replay')
        return M.audit(t,c,f)
    fields(q,('training','challenge','frozen','audit','target'),('limit','cap'))
    t,c,f,a,target=(q[k] for k in ('training','challenge','frozen','audit','target'))
    if not M.verify(t,c,f,a):raise ValueError('periodic bridge requires verified finite audit')
    # M280's original bridge validates literal target semantics on training.
    # Check the declared semantics on the held-out rows as well.
    names,rows,i,_=M.read_request(c)
    g=P.atom(target)
    if any(j>=len(names) or j==i for j in g[0][1:]) or any(M.holds(g,r)!=bool(r[i]) for r in rows):
        raise ValueError('target interpretation disagrees with challenge records')
    lim=q.get('limit',1000);cap=q.get('cap',100000)
    if report is None:return P.batch(t,f,a,target,lim,cap)
    return report.get('limit')==lim and report.get('cap')==cap and semantic_same(report.get('target_atom'),target) and P.verify(t,f,a,report)


def execute(mode,q,bank=None,kind='divisibility',cap=None,seconds=30,report=None):
    spec=MODES[mode]
    if spec.engine=='M281':out=m281(mode,q,bank,kind,cap,seconds,report)
    elif spec.engine=='M279':out=m279(mode,q,report)
    else:out=m280(mode,q,report)
    if report is not None:return out is True
    if out is None:return {'status':'UNKNOWN_NO_CERTIFICATE'}
    if type(out) is not dict:raise ValueError('unexpected engine result')
    return out
