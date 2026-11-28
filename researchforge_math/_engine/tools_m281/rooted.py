"""Exact rooted subdivided double-star certificates via indegree pruning.
For m=a+b+2, center 0 forces adjacent hub m. For second hub x,
S={x}+its leaves, and f_x(y)=m-|x-y| for y!=x, f_x(x)=m-x.
Differences 1..m-1 are unique iff f_x restricts to a permutation of S.
S must be a union of directed cycles containing the cycle of x.
"""
from collections import deque
from math import gcd,isqrt
from tools_m225.common import digest
from .gtc_adapter import NAMES,v2

def mapping(m,x):return [0]+[m-(x if y==x else abs(x-y)) for y in range(1,m)]

def cycles(m,x):
    f=mapping(m,x);ind=[0]*m
    for y in range(1,m):ind[f[y]]+=1
    q=deque(y for y in range(1,m) if not ind[y]);alive=bytearray(b'\x01')*m;alive[0]=0
    while q:
        y=q.popleft();alive[y]=0;z=f[y];ind[z]-=1
        if not ind[z]:q.append(z)
    out=[]
    for y in range(1,m):
        if not alive[y]:continue
        c=[];z=y
        while alive[z]:c.append(z);alive[z]=0;z=f[z]
        assert z==y;out.append(c)
    return out

def possible(m,certificate=False):
    if type(m) is not int or not 4<=m<=2048:raise ValueError('m')
    mask=0;rows=[]
    for x in range(1,m):
        cs=cycles(m,x);chosen=next((c for c in cs if x in c),None)
        r=0
        if chosen is not None:
            r=1<<len(chosen)
            for c in cs:
                if c is not chosen:r|=r<<len(c)
        mask|=r
        if certificate:rows.append([x,sorted(map(len,cs)),len(chosen) if chosen is not None else 0,r])
    counts=[i-1 for i in range(2,m-1) if mask>>i&1]
    return (counts,rows) if certificate else counts

def construct(m,k):
    for x in range(1,m):
        cs=cycles(m,x);chosen=next((c for c in cs if x in c),None)
        if chosen is None:continue
        sizes={len(chosen):chosen[:]}
        for c in cs:
            if c is chosen:continue
            for n,s in list(sizes.items()):
                if n+len(c)<=k+1:sizes.setdefault(n+len(c),s+c)
        if k+1 in sizes:
            s=set(sizes[k+1]);return {'center':0,'hub_m':m,'hub_x':x,'leaves_x':sorted(s-{x}),'leaves_m':sorted(set(range(1,m))-s)}
    return None

def verify_label(a,b,w):
    try:
        m=a+b+2;x=w['hub_x'];A=w['leaves_m'];B=w['leaves_x']
        if w['center']!=0 or w['hub_m']!=m or sorted([len(A),len(B)])!=sorted([a,b]) or sorted([0,m,x,*A,*B])!=list(range(m+1)):return False
        ds=[m,x,*[abs(m-i) for i in A],*[abs(x-i) for i in B]]
        return sorted(ds)==list(range(1,m+1))
    except (TypeError,KeyError,ValueError):return False

def signature(a,b):
    m=a+b+2;gap=b-a
    return [m,a%2,b%2,gcd(a,b),gcd(a,m),gcd(b,m),int(all(m%d for d in range(2,isqrt(m)+1))),gap%3,gap%5,gap%7,a%3,a%5,b%3,b%5,v2(a),v2(b),v2(m),gcd(gap,m)]

def hunt(start=424,stop=800):
    """Target equal 18-feature signatures rather than random larger cases."""
    if type(start) is not int or type(stop) is not int or not 4<=start<=stop<=2048:raise ValueError("rooted hunt bounds")
    examined=0;tested=0
    for m in range(start,stop+1):
        groups={}
        for a in range(1,(m-2)//2+1):
            b=m-2-a;sig=tuple(signature(a,b));groups.setdefault(sig,[]).append((a,b));examined+=1
        repeats=[xs for xs in groups.values() if len(xs)>1]
        if not repeats:continue
        counts,cert=possible(m,True);p=set(counts);tested+=1
        for group in repeats:
            good=[(a,b) for a,b in group if a in p or b in p];bad=[(a,b) for a,b in group if a not in p and b not in p]
            if good and bad:
                a,b=good[0];u,v=bad[0];w=construct(m,a if a in p else b);assert verify_label(a,b,w)
                return {'status':'COLLISION','good':[a,b],'bad':[u,v],'observables':signature(a,b),'names':NAMES[:-1],'label':w,'m':m,'attainable':counts,'hub_certificate':cert,'examined':examined,'moduli_tested':tested}
    return {'status':'UNKNOWN_BOUNDED_SEARCH','examined':examined,'moduli_tested':tested,'range':[start,stop]}

def verify_hunt(r):
    """Independent cycle extraction: iterate each functional-graph path to its
    first repeat, then union distinct cycles. Compare exact hub reachability.
    """
    try:
        a,b=r['good'];u,v=r['bad'];m=a+b+2
        if r['status']!='COLLISION' or m!=u+v+2 or m!=r['m'] or not 4<=m<=2048 or not (1<=a<=b and 1<=u<=v):return False
        if r['names']!=NAMES[:-1] or r['observables']!=signature(a,b) or signature(a,b)!=signature(u,v) or not verify_label(a,b,r['label']):return False
        rows=[];overall=0
        for x in range(1,m):
            f=mapping(m,x);done=set();cs=[]
            for y in range(1,m):
                path=[];where={};z=y
                while z not in done and z not in where:where[z]=len(path);path.append(z);z=f[z]
                if z in where:cs.append(path[where[z]:])
                done.update(path)
            selected=next((c for c in cs if x in c),None);bits=0
            if selected is not None:
                bits=1<<len(selected)
                for c in cs:
                    if c is not selected:bits|=bits<<len(c)
            rows.append([x,sorted(map(len,cs)),len(selected) if selected is not None else 0,bits]);overall|=bits
        counts=[k-1 for k in range(2,m-1) if overall>>k&1]
        return rows==r['hub_certificate'] and counts==r['attainable'] and (a in counts or b in counts) and u not in counts and v not in counts
    except (ValueError,TypeError,IndexError,KeyError,AssertionError):return False
