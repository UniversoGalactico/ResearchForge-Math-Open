"""Exact rooted subdivided double stars, per GTRE M27 AG07 T5.
Not an oracle for arbitrary trees or unrestricted GTC.
"""
from itertools import combinations
from math import gcd,isqrt

def possible_counts(m):
    """For root=0, hub A=m, enumerate B=x and all cycle unions containing x.
    A leaf count a=m-2-b. S={x}+B's leaf labels, |S|=b+1.
    """
    if type(m)is not int or not 4<=m<=400: raise ValueError('m in [4,400]')
    possible=set()
    for x in range(1,m):
        f={y:m-(x if y==x else abs(x-y)) for y in range(1,m)}
        visited=set();cycles=[]
        for y in f:
            path=[];idx={}
            while y in f and y not in visited and y not in idx:
                idx[y]=len(path);path.append(y);y=f[y]
            if y in idx:cycles.append(path[idx[y]:])
            visited.update(path)
        selected=next((c for c in cycles if x in c),None)
        if selected is None:continue
        reachable=1<<len(selected)
        for c in cycles:
            if c is not selected:reachable|=reachable<<len(c)
        possible.update(k-1 for k in range(2,m-1) if reachable>>k&1)
    return possible

def brute(a,b):
    m=a+b+2
    for k in (a,b):
        for x in range(1,m):
            for leaves in combinations([y for y in range(1,m) if y!=x],k):
                diff=[m,x]+[abs(x-y) for y in leaves]+[m-y for y in range(1,m) if y!=x and y not in leaves]
                if sorted(diff)==list(range(1,m+1)):return True
    return False

def dataset(max_a=32,limit=50000):
    if type(max_a)is not int or not 1<=max_a<=100:raise ValueError('max_a in [1,100]')
    cache={m:possible_counts(m) for m in range(4,2*max_a+3)}
    rows=[]
    for a in range(1,max_a+1):
        for b in range(a,max_a+1):
            m=a+b+2;possible=cache[m];root=int(a in possible or b in possible)
            prime=int(all(m%d for d in range(2,isqrt(m)+1)))
            rows.append([a,b,m,b-a,gcd(a,b),gcd(a,m),gcd(b,m),prime,root])
    return {'features':['a','b','m','gap','gcd_ab','gcd_am','gcd_bm','prime_m','root_zero'],'target':'root_zero','rows':rows,'limit':limit}
