"""Bounded prime certificate generation. Miller-Rabin and Pollard rho are
search heuristics ONLY; accepted primality uses recursive Lucas certificates.
The verifier needs no factoring, randomization or external dependencies.
"""
from collections import Counter
from math import gcd,isqrt
from random import Random
from time import monotonic

class Limit(Exception):pass
SMALL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)

def probable(n):
    if n<2:return False
    for p in SMALL:
        if n%p==0:return n==p
    d=n-1;s=0
    while d%2==0:d//=2;s+=1
    for a in SMALL:
        if a>=n:continue
        x=pow(a,d,n)
        if x in (1,n-1):continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:break
        else:return False
    return True

def verify(n,cert):
    try:
        if type(n) is not int or not 2<=n or n.bit_length()>256 or type(cert) is not dict or set(cert)!={'root','nodes'} or cert['root']!=n:return False
        nodes=cert['nodes']
        if type(nodes) is not dict or len(nodes)>2048:return False
        seen=set()
        def visit(p):
            if p in seen:return True
            if p==2:seen.add(p);return True
            if p<3 or p%2==0:return False
            z=nodes.get(str(p))
            if type(z) is not dict or set(z)!={'factors','witness'}:return False
            fs=z['factors'];a=z['witness']
            if type(a) is not int or not 1<a<p or type(fs) is not list or not 1<=len(fs)<=256:return False
            prod=1;last=1
            for q,e in fs:
                if type(q) is not int or type(e) is not int or not last<q<p or not 1<=e<=p.bit_length():return False
                last=q;prod*=q**e
                if prod>p-1 or not visit(q):return False
            if prod!=p-1 or pow(a,p-1,p)!=1 or any(gcd(pow(a,(p-1)//q,p)-1,p)!=1 for q,e in fs):return False
            seen.add(p);return True
        return visit(n) and set(nodes)=={str(p) for p in seen if p!=2}
    except (ValueError,TypeError,KeyError,IndexError,OverflowError,RecursionError):return False

def prove(n,seconds=5,steps=500000):
    if type(n) is not int or n<2 or n.bit_length()>256 or type(seconds) not in (int,float) or not 0<seconds<=120 or type(steps) is not int or not 1<=steps<=10**8:raise ValueError('prime budget')
    start=monotonic();deadline=start+seconds;rng=Random(n);budget=steps;nodes={}
    def tick(k=1):
        nonlocal budget
        budget-=k
        if budget<0 or monotonic()>deadline:raise Limit
    def rho(v):
        if v%2==0:return 2
        for _ in range(16):
            x=rng.randrange(2,v-1);y=x;c=rng.randrange(1,v-1);d=1
            while d==1:
                tick();x=(x*x+c)%v;y=(y*y+c)%v;y=(y*y+c)%v;d=gcd(abs(x-y),v)
            if 1<d<v:return d
        raise Limit
    def factor(v,fs):
        tick()
        if v==1:return
        for p in SMALL:
            while v%p==0:fs[p]+=1;v//=p
        if v==1:return
        if probable(v):fs[v]+=1;return
        # Cheap deterministic trial for small residuals, then rho.
        if v<10**8:
            for p in range(49,isqrt(v)+1,2):
                tick()
                if v%p==0:factor(p,fs);factor(v//p,fs);return
            # v was declared composite by MR, so no trial divisor is unexpected.
            raise Limit
        a=rho(v);factor(a,fs);factor(v//a,fs)
    def build(p):
        tick()
        if p==2 or str(p) in nodes:return
        if not probable(p):raise Limit
        fs=Counter();factor(p-1,fs)
        for q in sorted(fs):build(q)
        for a in range(2,min(p,1024)):
            tick()
            if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in fs):
                nodes[str(p)]={'factors':[[q,fs[q]] for q in sorted(fs)],'witness':a};return
        raise Limit
    if not probable(n):return None
    try:
        build(n);r={'root':n,'nodes':nodes};return r if verify(n,r) else None
    except (Limit,RecursionError):return None

def factor_certified(n,seconds=20,steps=2000000):
    """Bounded integer factorization. Probable-prime leaves must receive
    complete Lucas certificates before the factorization can be accepted."""
    if type(n) is not int or n<2 or n.bit_length()>256 or type(seconds) not in (int,float) or not 0<seconds<=120 or type(steps) is not int or not 1<=steps<=10**8:raise ValueError('factor budget')
    deadline=monotonic()+seconds;budget=steps;fs=Counter();rng=Random(n)
    def tick():
        nonlocal budget
        budget-=1
        if budget<0 or monotonic()>deadline:raise Limit
    def rho(v):
        for _ in range(24):
            x=rng.randrange(2,v-1);y=x;c=rng.randrange(1,v-1);d=1
            while d==1:
                tick();x=(x*x+c)%v;y=(y*y+c)%v;y=(y*y+c)%v;d=gcd(x-y,v)
            if 1<d<v:return d
        raise Limit
    def rec(v):
        tick()
        if v==1:return
        for p in SMALL:
            while v%p==0:fs[p]+=1;v//=p
        if v==1:return
        if probable(v):fs[v]+=1;return
        if v<10**8:
            for p in range(49,isqrt(v)+1,2):
                tick()
                if v%p==0:rec(p);rec(v//p);return
            raise Limit
        a=rho(v);rec(a);rec(v//a)
    try:
        rec(n);out=[]
        for p,e in sorted(fs.items()):
            left=deadline-monotonic()
            if left<=0:raise Limit
            c=prove(p,seconds=min(10,left),steps=max(1,min(budget,500000)))
            if c is None:raise Limit
            out.append({'prime':p,'exponent':e,'certificate':c})
        return out if verify_factorization(n,out) else None
    except (Limit,RecursionError):return None

def verify_factorization(n,fs):
    try:
        if type(n) is not int or n<2 or n.bit_length()>256 or type(fs) is not list or not 1<=len(fs)<=256:return False
        z=1;last=1
        for a in fs:
            if type(a) is not dict or set(a)!={'prime','exponent','certificate'}:return False
            p,e=a['prime'],a['exponent']
            if type(p) is not int or type(e) is not int or not last<p<=n or not 1<=e<=n.bit_length() or not verify(p,a['certificate']):return False
            last=p;z*=p**e
            if z>n:return False
        return z==n
    except (ValueError,TypeError,KeyError,IndexError,OverflowError):return False
