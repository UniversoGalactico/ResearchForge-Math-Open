"""Compressed refutations of entire vocabularies by opposite-truth collisions."""
from collections import defaultdict
from tools_m225.common import digest
SCHEMA='rf.m281.observation.v1'

def parse(q):
    if type(q) is not dict or set(q)!={'features','rows','target'}:raise ValueError('request fields')
    names=q['features'];rows=q['rows'];t=q['target']
    if type(names) is not list or not 2<=len(names)<=21 or any(type(n) is not str or not n for n in names) or len(set(names))!=len(names) or t not in names:raise ValueError('feature names')
    if type(rows) is not list or not 1<=len(rows)<=12000:raise ValueError('rows')
    ix=names.index(t)
    for r in rows:
        if type(r) is not list or len(r)!=len(names) or any(type(x) is not int or x.bit_length()>4096 for x in r) or r[ix] not in (0,1):raise ValueError('row')
    return names,rows,ix,[i for i in range(len(names)) if i!=ix]

def equality(a,b,cols):return sum(1<<i for i,c in enumerate(cols) if a[c]==b[c])

def cover(k,masks):
    covered=bytearray(1<<k);maximal=[]
    for m in sorted(set(masks),key=lambda x:(-x.bit_count(),x)):
        if covered[m]:continue
        maximal.append(m);s=m
        while True:
            covered[s]=1
            if not s:break
            s=(s-1)&m
    return covered,maximal

def minimal_distinguishing(covered,k):
    out=[]
    for m,c in enumerate(covered):
        if c:continue
        b=m;minimal=True
        while b:
            bit=b&-b;b-=bit
            if not covered[m^bit]:minimal=False;break
        if minimal:out.append(m)
    return out

def solve(q,cap=5_000_000):
    names,rows,t,cols=parse(q);k=len(cols)
    if type(cap) is not int or not 1<=cap<=100_000_000:raise ValueError('cap')
    a=[i for i,r in enumerate(rows) if r[t]==0];b=[i for i,r in enumerate(rows) if r[t]==1]
    if len(a)>len(b):a,b=b,a
    banks=[defaultdict(int) for _ in cols]
    for j,i in enumerate(b):
        for c,bank in zip(cols,banks):bank[rows[i][c]]|=1<<j
    full=(1<<len(b))-1;seen={};operations=0;complete=True
    for i in a:
        groups=[(0,full)] if full else []
        for f,(c,bank) in enumerate(zip(cols,banks)):
            same=bank.get(rows[i][c],0);next_groups=[]
            for m,p in groups:
                if operations>=cap:complete=False;break
                operations+=1;yes=p&same;no=p^yes
                if yes:next_groups.append((m|(1<<f),yes))
                if no:next_groups.append((m,no))
            if not complete:break
            groups=next_groups
        if not complete:break
        for m,p in groups:
            if m not in seen:seen[m]=[i,b[(p&-p).bit_length()-1]]
    covered,maximal=cover(k,seen)
    minimal=minimal_distinguishing(covered,k) if complete else []
    return {'schema':SCHEMA,'request_sha256':digest(q),'scope':'literal finite records; collisions refute every function on listed observables',
            'features':[names[i] for i in cols],'complete':complete,'opposite_pairs':len(a)*len(b),'operations':operations,
            'refuted_feature_subsets':sum(covered),'total_feature_subsets':1<<k,
            'maximal_collisions':[{'mask':m,'pair':seen[m]} for m in maximal],
            'minimal_finite_distinguishers':minimal}

def verify(q,r,cap=10_000_000):
    """Replay concrete pairs, independently group rows on minimal separators.
    Completeness follows because every nonrefuted subset contains a separator.
    """
    try:
        names,rows,t,cols=parse(q);k=len(cols)
        if r['schema']!=SCHEMA or r['request_sha256']!=digest(q) or r['features']!=[names[i] for i in cols] or type(r['complete']) is not bool:return False
        masks=[]
        for item in r['maximal_collisions']:
            m=item['mask'];i,j=item['pair']
            if type(m) is not int or not 0<=m<1<<k or any(type(a) is not int or not 0<=a<len(rows) for a in (i,j)) or rows[i][t]==rows[j][t] or equality(rows[i],rows[j],cols)!=m:return False
            masks.append(m)
        covered,maximal=cover(k,masks)
        if set(maximal)!=set(masks) or len(masks)!=len(maximal) or r['refuted_feature_subsets']!=sum(covered) or r['total_feature_subsets']!=1<<k:return False
        if not r['complete']:return r['minimal_finite_distinguishers']==[]
        ms=minimal_distinguishing(covered,k)
        if ms!=r['minimal_finite_distinguishers'] or len(ms)*len(rows)>cap:return False
        for m in ms:
            ix=[c for j,c in enumerate(cols) if m>>j&1];seen={}
            for row in rows:
                sig=tuple(row[c] for c in ix);v=row[t]
                if sig in seen and seen[sig]!=v:return False
                seen[sig]=v
        return True
    except (TypeError,ValueError,KeyError,IndexError,OverflowError):return False
