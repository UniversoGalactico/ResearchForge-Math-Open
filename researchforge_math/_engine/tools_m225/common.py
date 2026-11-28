"""Shared exact input validation and deterministic resource budgets."""
from dataclasses import dataclass
import hashlib,json

def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False,allow_nan=False).encode()).hexdigest()

def integer(x,lo,hi):
    if type(x) is not int or not lo<=x<=hi: raise ValueError(f'expected integer {lo}..{hi}')
    return x

def tree(n,edges,root=0,cap=4096):
    integer(n,1,cap);integer(root,0,n-1)
    if not isinstance(edges,(tuple,list)) or len(edges)!=n-1:raise ValueError('expected n-1 tree edges')
    g=[[] for _ in range(n)];seen=set()
    for i,p in enumerate(edges):
        if not isinstance(p,(tuple,list)) or len(p)!=2:raise ValueError('edge pair')
        a,b=p;integer(a,0,n-1);integer(b,0,n-1)
        key=tuple(sorted((a,b)))
        if a==b or key in seen:raise ValueError('loop or repeated edge')
        seen.add(key);g[a].append((b,i));g[b].append((a,i))
    order=[root];parent={root:-1};ch=[[] for _ in range(n)]
    for v in order:
        for w,i in g[v]:
            if w not in parent:parent[w]=v;ch[v].append((w,i));order.append(w)
    if len(order)!=n:raise ValueError('disconnected')
    return g,order,ch

def graceful(n,edges,labels):
    try:
        tree(n,edges)
        return type(labels) is list and all(type(x)is int for x in labels) and sorted(labels)==list(range(n)) and sorted(abs(labels[u]-labels[v]) for u,v in edges)==list(range(1,n))
    except (ValueError,TypeError,IndexError):return False

class Exhausted(Exception):pass
@dataclass
class Budget:
    limit:int
    work:int=0
    def tick(self,k=1):
        self.work+=k
        if self.work>self.limit:raise Exhausted
