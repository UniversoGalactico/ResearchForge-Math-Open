"""Integer inequality refutation with locally checked cut/branch certificates.
Rows encode a.x >= b. Variables are unrestricted mathematical integers.
Search uses exact rational relaxation, gcd rounding and sparse elimination.
No completeness or unbounded termination claim. Checker never calls search.
"""
from math import gcd,lcm
from fractions import Fraction
from time import monotonic
from itertools import combinations,product
from tools_m276 import linear
from tools_m225.common import digest

MAX_COEFF=10**12
MAX_D=12
MAX_INPUT_ROWS=48
MAX_ROWS=112
MAX_NODES=511
MAX_DEPTH=24
DEFAULT={'max_nodes':63,'max_depth':12,'max_cuts':32,'seconds':5,'max_pivots':512}
CAP={'max_nodes':MAX_NODES,'max_depth':MAX_DEPTH,'max_cuts':64,'seconds':60,'max_pivots':2048}
SCHEMA='rf.m277.integer_cuts.v1'


def integer(x,lo,hi):return type(x) is int and lo<=x<=hi

def row_ok(r,d):return type(r)is list and len(r)==d+1 and all(integer(v,-MAX_COEFF,MAX_COEFF) for v in r)
def rows_ok(rs,d,n=MAX_INPUT_ROWS):return type(rs)is list and len(rs)<=n and all(row_ok(r,d) for r in rs)
def negate(r):return [-x for x in r[:-1]]+[1-r[-1]]
def holds(r,x):return sum(a*b for a,b in zip(r[:-1],x))>=r[-1]
def witness(rows,x,d):return type(x)is list and len(x)==d and all(integer(v,-MAX_COEFF,MAX_COEFF) for v in x) and all(holds(r,x) for r in rows)
def parse(q):
    if type(q)is not dict or not {'variables','assumptions','goals'}<=set(q)<={'variables','assumptions','goals','limits'}:raise ValueError('integer sequent fields')
    d=q['variables'];a=q['assumptions'];g=q['goals'];lim=q.get('limits',{})
    if not integer(d,1,MAX_D) or not rows_ok(a,d) or not rows_ok(g,d) or len(a)+len(g)>MAX_INPUT_ROWS or any(not row_ok(negate(r),d) for r in g):raise ValueError('integer sequent bounds')
    if type(lim)is not dict or not set(lim)<=set(DEFAULT) or any(not integer(v,0 if k=='max_cuts' else 1,CAP[k]) for k,v in lim.items()):raise ValueError('search limits')
    return d,a,g,{**DEFAULT,**lim}

def meta(q):return {'schema':SCHEMA,'scope':'unrestricted_integer_linear_implication_for_literal_rows','request_sha256':digest(q)}
def ceildiv(a,b):return -((-a)//b)
def rounded(r):
    g=gcd(*r[:-1]);return [a//g for a in r[:-1]]+[ceildiv(r[-1],g)] if g>1 else None

def combine(rows,terms):
    r=[0]*len(rows[0])
    for i,w in terms:
        for j,v in enumerate(rows[i]):r[j]+=w*v
    return r

def contradiction(r):return not any(r[:-1]) and r[-1]>0

def split_rows(d,i,k):
    a=[0]*d;a[i]=-1;b=[0]*d;b[i]=1
    return a+[-k],b+[k+1]


def verify_tree(d,root,tree,limits):
    """Local syntactic replay: only preceding local lines, positive integer
    combinations, exact gcd rounding and exhaustive two-way splits."""
    count=0
    def visit(rows,t,depth):
        nonlocal count
        count+=1
        if count>limits['max_nodes'] or depth>limits['max_depth'] or type(t)is not dict or set(t)!={'cuts','end'}:return False
        lines=t['cuts'];e=t['end']
        if type(lines)is not list or len(lines)>limits['max_cuts']+1 or len(rows)+len(lines)>MAX_ROWS:return False
        rows=list(rows)
        for s in lines:
            if type(s)is not dict or 'rule' not in s or 'row' not in s or not row_ok(s['row'],d):return False
            if s['rule']=='round':
                if set(s)!={'rule','source','row'} or not integer(s['source'],0,len(rows)-1):return False
                r=rounded(rows[s['source']])
            elif s['rule']=='combine':
                if set(s)!={'rule','terms','row'} or type(s['terms'])is not list or not 1<=len(s['terms'])<=len(rows):return False
                last=-1
                for item in s['terms']:
                    if type(item)is not list or len(item)!=2 or not integer(item[0],last+1,len(rows)-1) or not integer(item[1],1,MAX_COEFF):return False
                    last=item[0]
                r=combine(rows,s['terms'])
            else:return False
            if r!=s['row']:return False
            rows.append(r)
        if type(e)is not dict:return False
        if set(e)=={'contradiction'}:return integer(e['contradiction'],0,len(rows)-1) and contradiction(rows[e['contradiction']])
        if set(e)!={'variable','floor','left','right'} or not integer(e['variable'],0,d-1) or not integer(e['floor'],-MAX_COEFF+1,MAX_COEFF-1):return False
        a,b=split_rows(d,e['variable'],e['floor'])
        return visit(rows+[a],e['left'],depth+1) and visit(rows+[b],e['right'],depth+1)
    return visit(root,tree,0)


def verify(q,z):
    try:
        d,a,g,lim=parse(q);m=meta(q)
        if type(z)is not dict or any(type(z.get(k))is not type(v) or z[k]!=v for k,v in m.items()):return False
        r=a+[negate(v) for v in g]
        if z.get('status')=='PROVED':return set(z)==set(m)|{'status','proof'} and verify_tree(d,r,z['proof'],lim)
        if z.get('status')=='REFUTED':return set(z)==set(m)|{'status','witness'} and witness(r,z['witness'],d)
        return False
    except (ValueError,TypeError,IndexError,KeyError,ArithmeticError,RecursionError,OverflowError):return False


def relaxation(d,rows,seconds,pivots):
    # A x - slack = b, x=x+ - x-. Dual has nonnegative row weights
    # because slack columns are negative units; free x forces sum w*a=0.
    cols=[{i:r[j]*s for i,r in enumerate(rows) if r[j]} for s in (1,-1) for j in range(d)]
    cols.extend({i:-1} for i in range(len(rows)))
    status,v,_=linear.feasible(cols,[r[-1] for r in rows],pivots,seconds)
    if status=='FEASIBLE':return status,[v[j]-v[d+j] for j in range(d)]
    if status=='INFEASIBLE':
        den=lcm(*(x.denominator for x in v),1);weights=[int(x*den) for x in v];g=gcd(*weights)
        if g:weights=[w//g for w in weights]
        return status,[[i,w] for i,w in enumerate(weights) if w]
    return status,None


def solve(q,outer_deadline=None):
    d,a,g,lim=parse(q);m=meta(q);root=a+[negate(r) for r in g];deadline=monotonic()+lim['seconds'];nodes=0
    if outer_deadline is not None:deadline=min(deadline,outer_deadline)
    def visit(rows,depth):
        nonlocal nodes
        nodes+=1
        if nodes>lim['max_nodes'] or depth>lim['max_depth'] or monotonic()>=deadline:return 'UNKNOWN',None
        rows=list(rows);steps=[];seen={tuple(r) for r in rows}
        def add(s):
            r=s['row']
            if len(rows)>=MAX_ROWS or not row_ok(r,d) or tuple(r) in seen:return False
            rows.append(r);steps.append(s);seen.add(tuple(r));return True
        def closing():return next((i for i,r in enumerate(rows) if contradiction(r)),None)
        def close(i):return 'PROVED',{'cuts':steps,'end':{'contradiction':i}}
        # Strengthen by divisibility; prioritize strongest primitive rows.
        def rounds():
            for i,r in enumerate(list(rows)):
                if len(steps)>=lim['max_cuts']:break
                rr=rounded(r)
                if rr is not None:add({'rule':'round','source':i,'row':rr})
        rounds();bad=closing()
        if bad is not None:return close(bad)
        # First exact rational relaxation avoids saturating easy cases.
        def lp():return relaxation(d,rows,max(0,deadline-monotonic()),lim['max_pivots'])
        def finish(status,v):
            if status=='INFEASIBLE':
                if not v or any(not integer(w,1,MAX_COEFF) for _,w in v):return 'UNKNOWN',None
                r=combine(rows,v)
                if not contradiction(r) or not add({'rule':'combine','terms':v,'row':r}):return 'UNKNOWN',None
                return close(len(rows)-1)
            if status=='FEASIBLE':
                if all(x.denominator==1 for x in v):
                    p=[int(x) for x in v]
                    return ('REFUTED',p) if witness(root,p,d) else ('UNKNOWN',None)
                # An exact witness search is not a proof branch. Test nearby
                # lattice points before spending the cut/branch budget. A
                # candidate must satisfy the original sequent countermodel.
                choices=[]
                for x in v:
                    lo=x.numerator//x.denominator
                    choices.append([lo] if x.denominator==1 else ([lo,lo+1] if x-lo<=Fraction(1,2) else [lo+1,lo]))
                for i,point in enumerate(product(*choices)):
                    if i>=256 or monotonic()>=deadline:break
                    p=list(point)
                    if witness(root,p,d):return 'REFUTED',p
            return None
        status,v=lp();end=finish(status,v)
        if end is not None:return end
        if status!='FEASIBLE':return 'UNKNOWN',None
        # Focused cutting-plane synthesis: eliminate an opposing variable,
        # then gcd-round the resulting inequality. Only violated cuts matter
        # to this rational countermodel; unrounded combinations remain valid.
        while len(steps)+2<=lim['max_cuts'] and len(rows)+2<=MAX_ROWS and monotonic()<deadline:
            best=None
            for i,j in combinations(range(len(rows)),2):
                if monotonic()>=deadline:break
                a1,b1=rows[i],rows[j]
                for k in range(d):
                    if a1[k]*b1[k]>=0:continue
                    gg=gcd(a1[k],b1[k]);terms=[[i,abs(b1[k])//gg],[j,abs(a1[k])//gg]]
                    if any(w>MAX_COEFF for _,w in terms):continue
                    r=combine(rows,terms);rr=rounded(r)
                    if rr is None or tuple(rr) in seen or not row_ok(r,d) or not row_ok(rr,d) or holds(rr,v):continue
                    score=(rr[-1]-sum(a*x for a,x in zip(rr[:-1],v)),-sum(abs(x) for x in rr[:-1]),-i,-j,-k)
                    if best is None or score>best[0]:best=(score,terms,r,rr)
            if best is None:break
            _,terms,r,rr=best
            if tuple(r) in seen:i=rows.index(r)
            else:
                if not add({'rule':'combine','terms':terms,'row':r}):break
                i=len(rows)-1
            if not add({'rule':'round','source':i,'row':rr}):break
            bad=closing()
            if bad is not None:return close(bad)
            status,v=lp();end=finish(status,v)
            if end is not None:return end
            if status!='FEASIBLE':return 'UNKNOWN',None
        # Branch on most fractional coordinate. Both exhaustive branches
        # must close, or a single actual integer counterexample refutes.
        if depth>=lim['max_depth'] or len(rows)>=MAX_ROWS:return 'UNKNOWN',None
        frac=[(min(x%1,1-x%1),-i) for i,x in enumerate(v) if x.denominator!=1]
        if not frac:return 'UNKNOWN',None
        _,ni=max(frac);i=-ni;k=v[i].numerator//v[i].denominator
        if not integer(k,-MAX_COEFF+1,MAX_COEFF-1):return 'UNKNOWN',None
        l,r=split_rows(d,i,k);sl,pl=visit(rows+[l],depth+1)
        if sl=='REFUTED':return sl,pl
        sr,pr=visit(rows+[r],depth+1)
        if sr=='REFUTED':return sr,pr
        if sl==sr=='PROVED':return 'PROVED',{'cuts':steps,'end':{'variable':i,'floor':k,'left':pl,'right':pr}}
        return 'UNKNOWN',None
    status,data=visit(root,0)
    if status=='UNKNOWN':return {**m,'status':status,'reason':'SEARCH_OR_RESOURCE_LIMIT'}
    z={**m,'status':status,('proof' if status=='PROVED' else 'witness'):data}
    if not verify(q,z):raise ArithmeticError('integer certificate replay failed')
    return z
