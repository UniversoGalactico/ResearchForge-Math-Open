"""Bridge selected literal linear guards to the checked M277 integer-cut engine.
No implicit inference of a domain from data, no assertion that feature semantics are faithful.
"""
from . import campaign
from tools_m277 import cuts

def sequent(q,r,index,domain,target,*,_replay=True):
    names,rows,t,opt=campaign.parse(q)
    if type(index)is not int or index<0 or index>=opt['limit']:raise ValueError('law index')
    if _replay and not campaign.verify(q,r):raise ValueError('campaign replay failed')
    law=r['laws'][index];atoms=campaign.atom_bank(len(names),t,opt);coords=[i for i in range(len(names)) if i!=t];d=len(coords)
    if not cuts.rows_ok(domain,d) or not cuts.row_ok(target,d):raise ValueError('explicit linear domain and target row')
    a=list(domain)
    for i in law['guards']:
        kind,terms,c,_=atoms[i]
        if kind!='ge':raise ValueError('only linear guards in this bridge')
        row=[0]*d
        for j,w in terms:row[coords.index(j)]=w
        a.append(row+[c])
    g=target if law['target']==1 else cuts.negate(target)
    # Check observed data against the declared interpretation; this is NOT a proof of faithfulness.
    for row in rows:
        point=[row[i] for i in coords]
        if all(cuts.holds(x,point) for x in domain) and bool(row[t])!=cuts.holds(target,point):raise ValueError('target disagrees with supplied in-domain records')
    return {'variables':d,'assumptions':a,'goals':[g]}

def run(q,r,index,domain,target,formal=False):
    s=sequent(q,r,index,domain,target);return solve_sequent(s,formal)

def solve_sequent(s,formal=False):
    z=cuts.solve(s);verified=cuts.verify(s,z)
    out={'scope':'literal_integer_sequent_only','sequent':s,'result':z,'arithmetic_verified':verified,'lean_checked':False}
    if formal and verified:
        from tools_m272 import entry
        from plugins.backward_discovery_m277 import ENGINES
        kind=next(k for m,k in ENGINES.values() if m is cuts)
        f=entry.check({'kind':kind,'request':s,'report':z},None,90);out['lean_report']=f;out['lean_checked']=f['lean_checked']
    return out


def batch(q,r,domain,target,limit=20,formal=False):
    """Attempt a bounded portfolio of nonvacuous observed survivors. Never promotes UNKNOWN."""
    if type(limit)is not int or not 1<=limit<=100:raise ValueError('proof batch cap')
    if not campaign.verify(q,r):raise ValueError('campaign replay failed')
    names,rows,t,opt=campaign.parse(q);atoms=campaign.atom_bank(len(names),t,opt)
    candidates=[i for i,l in enumerate(r['laws']) if l['status']=='SURVIVES_CORPUS' and all(atoms[g][0]=='ge' for g in l['guards'])]
    candidates.sort(key=lambda i:(-r['laws'][i]['support'],len(r['laws'][i]['guards']),i));out=[]
    for i in candidates[:limit]:
        s=sequent(q,r,i,domain,target,_replay=False)
        out.append({'law':i,**solve_sequent(s,formal)})
    return {'scope':'literal_integer_sequents_only','eligible':len(candidates),'attempted':len(out),'results':out}
