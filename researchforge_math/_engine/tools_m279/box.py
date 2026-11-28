"""Explicit finite integer domains and a safe, small expression language."""
import itertools,math
from . import campaign

OPS={'add':2,'sub':2,'mul':2,'abs':1,'mod':2,'gcd':2,'eq':2,'ge':2,'lt':2,'and':2,'or':2,'not':1}
def evaluate(expr,env,depth=0):
    if depth>20:raise ValueError('expression depth')
    if type(expr)is int:
        if expr.bit_length()>1024:raise ValueError('integer size')
        return expr
    if type(expr)is str:
        if expr not in env:raise ValueError('unknown variable')
        return env[expr]
    if type(expr)is not list or not expr or type(expr[0])is not str or expr[0] not in OPS or len(expr)!=OPS[expr[0]]+1:raise ValueError('expression')
    op=expr[0];xs=[evaluate(x,env,depth+1) for x in expr[1:]];a=xs[0];b=xs[-1]
    if op in ('and','or','not'):
        if any(type(x)is not bool for x in xs):raise ValueError('Boolean operands required')
        return a and b if op=='and' else a or b if op=='or' else not a
    if any(type(x)is not int for x in xs):raise ValueError('integer operands required')
    if op=='eq':return a==b
    if op=='ge':return a>=b
    if op=='lt':return a<b
    if op=='mod' and b<=0:raise ValueError('positive modulus required')
    v={'add':lambda:a+b,'sub':lambda:a-b,'mul':lambda:a*b,'abs':lambda:abs(a),'mod':lambda:a%b,'gcd':lambda:math.gcd(a,b)}[op]()
    if v.bit_length()>1024:raise ValueError('intermediate size')
    return v

def expand(q):
    if type(q)is not dict or not {'variables','derived','property'}<=set(q) or set(q)-{'variables','derived','property','where','campaign'}:raise ValueError('box fields')
    variables=q['variables'];derived=q['derived']
    if type(variables)is not dict or not 1<=len(variables)<=12 or type(derived)is not dict or set(derived)&set(variables) or 'target' in variables or 'target' in derived:raise ValueError('variables')
    if any(type(k)is not str or not k for k in [*variables,*derived]):raise ValueError('names')
    ranges=[];size=1
    for r in variables.values():
        if type(r)is not list or len(r)!=2 or any(type(i)is not int or i.bit_length()>1024 for i in r) or r[0]>r[1]:raise ValueError('inclusive bounds')
        size*=r[1]-r[0]+1
        if size>campaign.MAX_CASES:raise ValueError('finite box too large')
        ranges.append(range(r[0],r[1]+1))
    rows=[]
    for x in itertools.product(*ranges):
        env=dict(zip(variables,x))
        if 'where' in q:
            w=evaluate(q['where'],env)
            if type(w)is not bool:raise ValueError('where is Boolean')
            if not w:continue
        for k,e in derived.items():
            v=evaluate(e,env)
            if type(v)is not int:raise ValueError('derived must be integer')
            env[k]=v
        y=evaluate(q['property'],env)
        if type(y)is not bool:raise ValueError('property must be Boolean')
        rows.append([*env.values(),int(y)])
    opt=q.get('campaign',{})
    if type(opt)is not dict or set(opt)&{'features','rows','target'}:raise ValueError('campaign options')
    return {'features':[*variables,*derived,'target'],'rows':rows,'target':'target',**opt}

def run(q):
    request=expand(q);r=campaign.run(request)
    return {'schema':'rf.m279.finite_box.v1','scope':'every integer input in the literal finite box satisfying where','box_sha256':campaign.digest(q),'campaign':r}

def verify(q,r):
    try:return r['schema']=='rf.m279.finite_box.v1' and r['scope']=='every integer input in the literal finite box satisfying where' and r['box_sha256']==campaign.digest(q) and campaign.verify(expand(q),r['campaign'])
    except (TypeError,ValueError,KeyError):return False
