"""Exact phase-I simplex for nonnegative rational feasibility A*x=b.
The result is a primal vector or a Farkas separator, each checked without
replaying the search. Bland's rule avoids cycling; explicit resource bounds
return UNKNOWN instead of a mathematical negative conclusion.
"""
from fractions import Fraction as Q
from time import monotonic
from math import gcd,lcm
from tools_m225.common import digest

MAX_ROWS=128
MAX_COLS=1024
MAX_CELLS=100000
MAX_BITS=2048
MAX_INPUT=10**12
SCHEMA='rf.m276.rational_feasibility.v1'


def qwire(v):return [v.numerator,v.denominator]
def fromwire(v):
    if type(v)is not list or len(v)!=2 or any(type(i)is not int or i.bit_length()>MAX_BITS for i in v) or v[1]<=0 or gcd(v[0],v[1])!=1:raise ValueError('noncanonical rational')
    return Q(*v)

def check_primal(columns,b,x):
    if len(x)!=len(columns) or any(v<0 for v in x):return False
    acc=[Q(0)]*len(b)
    for v,col in zip(x,columns):
        if v:
            for i,a in col.items():acc[i]+=v*a
    return acc==b

def check_dual(columns,b,y):
    return len(y)==len(b) and sum(v*t for v,t in zip(y,b))>0 and all(sum(y[i]*v for i,v in col.items())<=0 for col in columns)

def feasible(columns,b,pivot_limit=256,seconds=5):
    """Internal exact backend, returns (status, vector, pivots).
    columns are sparse integer dictionaries; b is a vector of integers.
    At phase-I optimum >0, dual vector is a literal separator for original A,b.
    """
    m,n=len(b),len(columns)
    if m==0:return 'FEASIBLE',[Q(0)]*n,0
    if m>MAX_ROWS or n>MAX_COLS or m*(m+n)>MAX_CELLS:return 'LIMIT',None,0
    deadline=monotonic()+seconds
    # Normalize each RHS to nonnegative; artificial identity is a feasible basis.
    signs=[-1 if v<0 else 1 for v in b];rhs=[Q(s*v) for s,v in zip(signs,b)]
    tab=[{} for _ in b]
    for j,col in enumerate(columns):
        for i,v in col.items():
            if v:tab[i][j]=Q(v*signs[i])
    for i,row in enumerate(tab):row[n+i]=Q(1)
    basis=list(range(n,n+m));pivots=0
    while True:
        if monotonic()>deadline:return 'LIMIT',None,pivots
        # Reduced cost = c_j - c_B^T B^-1 A_j, with c_j=1 only on artificials.
        rc={j:Q(1) for j in range(n,n+m)}
        for i,j in enumerate(basis):
            if j>=n:
                for k,v in tab[i].items():rc[k]=rc.get(k,Q(0))-v
        entering=min((j for j,v in rc.items() if v<0),default=None)
        if entering is None:
            objective=sum(rhs[i] for i,j in enumerate(basis) if j>=n)
            if objective==0:
                x=[Q(0)]*n
                for i,j in enumerate(basis):
                    if j<n:x[j]=rhs[i]
                if not check_primal(columns,b,x):raise ArithmeticError('phase-I primal mismatch')
                return 'FEASIBLE',x,pivots
            y=[Q(signs[i])*(1-rc.get(n+i,Q(0))) for i in range(m)]
            if not check_dual(columns,b,y):raise ArithmeticError('phase-I dual mismatch')
            return 'INFEASIBLE',y,pivots
        if pivots>=pivot_limit:return 'LIMIT',None,pivots
        candidates=[(rhs[i]/row[entering],basis[i],i) for i,row in enumerate(tab) if row.get(entering,0)>0]
        if not candidates:raise ArithmeticError('phase-I objective unexpectedly unbounded')
        _,_,i=min(candidates);p=tab[i][entering];row={j:v/p for j,v in tab[i].items()};r=rhs[i]/p
        tab[i]=row;rhs[i]=r;basis[i]=entering
        for k in range(m):
            if k==i:continue
            f=tab[k].get(entering,0)
            if not f:continue
            rr=tab[k];rhs[k]-=f*r
            for j,v in row.items():
                z=rr.get(j,0)-f*v
                if z:rr[j]=z
                else:rr.pop(j,None)
            if any(max(v.numerator.bit_length(),v.denominator.bit_length())>MAX_BITS for v in rr.values()):return 'LIMIT',None,pivots
        if any(max(v.numerator.bit_length(),v.denominator.bit_length())>MAX_BITS for v in [*row.values(),*rhs]):return 'LIMIT',None,pivots
        pivots+=1


def parse(q):
    if type(q)is not dict or set(q)!={'matrix','rhs','max_pivots'}:raise ValueError('linear fields')
    A=q['matrix'];b=q['rhs'];cap=q['max_pivots']
    if type(A)is not list or not 1<=len(A)<=MAX_ROWS or type(b)is not list or len(b)!=len(A) or type(cap)is not int or not 1<=cap<=2048:raise ValueError('matrix limits')
    if type(A[0])is not list or not 1<=len(A[0])<=MAX_COLS or len(A)*(len(A)+len(A[0]))>MAX_CELLS:raise ValueError('matrix size')
    n=len(A[0]);m=len(A)
    if any(type(r)is not list or len(r)!=n or any(type(v)is not int or abs(v)>MAX_INPUT for v in r) for r in A) or any(type(v)is not int or abs(v)>MAX_INPUT for v in b):raise ValueError('integer matrix')
    return [{i:A[i][j] for i in range(m) if A[i][j]} for j in range(n)],b,cap

def meta(q):return {'schema':SCHEMA,'scope':'real_nonnegative_linear_feasibility_for_literal_rational_matrix','request_sha256':digest(q)}
def solve(q):
    A,b,k=parse(q);s,v,piv=feasible(A,b,k,10)
    if s=='LIMIT':return {**meta(q),'status':'UNKNOWN','pivots':piv}
    z={**meta(q),'status':s,'pivots':piv,'vector':[qwire(x) for x in v]}
    if not verify(q,z):raise ArithmeticError('linear result replay failed')
    return z

def verify(q,z):
    try:
        A,b,k=parse(q);m=meta(q)
        if type(z)is not dict or set(z)!=set(m)|{'status','pivots','vector'} or any(type(z[t])is not type(v) or z[t]!=v for t,v in m.items()) or type(z['pivots'])is not int or not 0<=z['pivots']<=k or type(z['vector'])is not list:return False
        n=len(A) if z['status']=='FEASIBLE' else len(b) if z['status']=='INFEASIBLE' else -1
        if len(z['vector'])!=n:return False
        v=list(map(fromwire,z['vector']))
        return check_primal(A,b,v) if z['status']=='FEASIBLE' else check_dual(A,b,v)
    except (ValueError,TypeError,IndexError,KeyError,ArithmeticError,OverflowError):return False
