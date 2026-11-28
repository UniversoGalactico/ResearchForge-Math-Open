"""Data-driven discovery, exact integer predicate semantics, no universal claim from samples."""
import hashlib, json, random, itertools, math
from collections import Counter

SCHEMA = 'rf.m279.campaign.v1'
MAX_CASES, MAX_FEATURES, MAX_ATOMS, MAX_LAWS = 100000, 40, 12000, 200000

def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode()).hexdigest()

def parse(q):
    if type(q) is not dict or not {'features','rows','target'} <= q.keys() or q.keys()-{'features','rows','target','seed','limit','thresholds','moduli','min_support','holdout_percent'}:
        raise ValueError('request fields')
    names, rows, target = q['features'], q['rows'], q['target']
    if type(names) is not list or not 2 <= len(names) <= MAX_FEATURES or any(type(n) is not str or not n or len(n)>80 for n in names) or len(set(names)) != len(names):
        raise ValueError('feature names')
    if type(target) is not str or target not in names: raise ValueError('target')
    if type(rows) is not list or not 1 <= len(rows) <= MAX_CASES: raise ValueError('rows')
    if any(type(r) is not list or len(r)!=len(names) or any(type(x) is not int or x.bit_length()>1024 for x in r) for r in rows): raise ValueError('exact integer rows only')
    t=names.index(target)
    if any(r[t] not in (0,1) for r in rows): raise ValueError('target must be Boolean encoded 0/1')
    # Deduplicate the declared feature vectors, not just their hashes.
    rows=sorted(set(map(tuple,rows)))
    options={k:q.get(k,v) for k,v in {'seed':279,'limit':30000,'thresholds':[-2,-1,0,1,2,3,4,5,8,10,16,32],'moduli':[2,3,4,5,6,7,8,9,10,11,12],'min_support':3,'holdout_percent':25}.items()}
    for k,lo,hi in [('seed',0,2**63-1),('limit',1,MAX_LAWS),('min_support',1,MAX_CASES),('holdout_percent',0,90)]:
        v=options[k]
        if type(v) is not int or not lo<=v<=hi: raise ValueError(k)
    for k,lo,hi in [('thresholds',-1000000,1000000),('moduli',2,128)]:
        v=options[k]
        if type(v) is not list or len(v)>32 or any(type(x) is not int or not lo<=x<=hi for x in v): raise ValueError(k)
        options[k]=sorted(set(v))
    return names,rows,t,options

def atom_bank(d,t,opt):
    ids=[i for i in range(d) if i!=t]
    directions=[((i,1),) for i in ids]+[((i,-1),) for i in ids]
    directions += [((i,a),(j,b)) for i,j in itertools.combinations(ids,2) for a,b in [(1,1),(1,-1),(-1,1),(-1,-1),(1,-2),(-2,1)]]
    # Interleave single-variable and multi-variable atoms via bounded bank; no target leakage by name.
    atoms=[]; seen=set()
    def add(atom):
        if atom not in seen and len(atoms)<MAX_ATOMS:
            seen.add(atom);atoms.append(atom)
    for direction in directions:
        for c in opt['thresholds']: add(('ge',direction,c,0))
    # A congruence and its negation are separate literals; canonical direction up to sign.
    for direction in directions:
        if direction[0][1]<0: continue
        for m in opt['moduli']:
            for r in range(m):
                add(('mod',direction,m,r));add(('notmod',direction,m,r))
    return atoms

def atom_holds(atom,row):
    kind,terms,c,r=atom
    value=sum(row[i]*a for i,a in terms)
    if kind=='ge': return value>=c
    if kind=='mod': return value%c==r
    if kind=='notmod': return value%c!=r
    raise ValueError('atom kind')

def masks_for(atoms,rows):
    # Compute each linear feature once. Byte arrays avoid repeated large-int OR.
    last=None;values=[];masks=[]; n=len(rows)
    for kind,terms,c,r in atoms:
        if terms!=last: values=[sum(row[i]*a for i,a in terms) for row in rows];last=terms
        bits=bytearray((n+7)//8)
        for i,x in enumerate(values):
            yes=x>=c if kind=='ge' else (x%c==r if kind=='mod' else x%c!=r)
            if yes: bits[i>>3]|=1<<(i&7)
        masks.append(int.from_bytes(bits,'little'))
    return masks

def candidate_bank(count,limit,rng):
    # Each law: conjunction of up to two guards implies target==0 or ==1.
    # Sample pairs without replacement using an index permutation with coprime stride.
    produced=0
    order=list(range(count)); rng.shuffle(order)
    for i in order:
        for y in (0,1):
            if produced>=limit:return
            yield (i,),y;produced+=1
    if count<2:return
    total=count*(count-1)//2
    start=rng.randrange(total);stride=rng.randrange(1,total+1)
    while math.gcd(stride,total)!=1:stride=stride%total+1
    # Unrank a triangular index in O(log n), without allocating O(n^2).
    for j in range(total):
        rank=(start+j*stride)%total
        lo,hi=0,count-1
        while lo+1<hi:
            mid=(lo+hi)//2
            if mid*(2*count-mid-1)//2<=rank:lo=mid
            else:hi=mid
        i=lo;k=i+1+rank-i*(2*count-i-1)//2
        for y in (0,1):
            if produced>=limit:return
            yield (i,k),y;produced+=1

def first(mask): return (mask & -mask).bit_length()-1 if mask else None

def run(q):
    names,rows,t,opt=parse(q);rng=random.Random(opt['seed']); n=len(rows)
    allmask=(1<<n)-1; order=list(range(n));rng.shuffle(order)
    holdout=sum(1<<i for i in order[:n*opt['holdout_percent']//100]);train=allmask^holdout
    target=sum(1<<i for i,row in enumerate(rows) if row[t]); atoms=atom_bank(len(names),t,opt)
    if len(atoms)*n>100_000_000 or opt['limit']*((n+7)//8)>256_000_000: raise ValueError('campaign work cap; split the corpus or reduce bank')
    masks=masks_for(atoms,rows);laws=[];counts=Counter();signatures=set()
    for guards,y in candidate_bank(len(atoms),opt['limit'],rng):
        premise=allmask
        for g in guards:premise &= masks[g]
        neg=target if y==0 else allmask^target
        bad=premise&neg; train_support=(premise&train).bit_count();hold_support=(premise&holdout).bit_count()
        if bad:status='REFUTED_ON_RECORD'; witness=first(bad&holdout) if bad&holdout else first(bad)
        elif not premise:status='VACUOUS_ON_CORPUS';witness=None
        elif train_support<opt['min_support'] or (holdout and hold_support==0):status='INSUFFICIENT_SUPPORT';witness=None
        else:status='SURVIVES_CORPUS';witness=None
        counts[status]+=1;signatures.add((premise,y))
        laws.append({'guards':list(guards),'target':y,'status':status,'support':premise.bit_count(),'train_support':train_support,'holdout_support':hold_support,'violations':bad.bit_count(),'counterexample':witness})
    return {'schema':SCHEMA,'request_sha256':digest(q),'scope':'declared_feature_records_only','features':names,'rows':[list(r) for r in rows],'atoms':atoms,'laws':laws,'summary':{'unique_rows':n,'atoms':len(atoms),'generated':len(laws),'distinct_observed_signatures':len(signatures),'counts':dict(counts),'universal_proofs':0},'holdout_indices':sorted(order[:n*opt['holdout_percent']//100])}

def verify(q,report):
    """Independent scalar replay per law, no bitset, no search trust.
    Verifies exact generated bank/order and each reported status and witness."""
    try:
        names,rows,t,opt=parse(q);rng=random.Random(opt['seed']);n=len(rows)
        order=list(range(n));rng.shuffle(order);hold=set(order[:n*opt['holdout_percent']//100]);atoms=atom_bank(len(names),t,opt)
        if report['schema']!=SCHEMA or report['request_sha256']!=digest(q) or report['scope']!='declared_feature_records_only' or report['features']!=names or report['rows']!=[list(r) for r in rows] or digest(report['atoms'])!=digest(atoms) or report['holdout_indices']!=sorted(hold):return False
        # Independent scalar evaluator, packed with an alternate bit convention.
        if len(atoms)*n>100_000_000 or opt['limit']*((n+7)//8)>256_000_000:return False
        sets=[sum(1<<(n-1-i) for i,row in enumerate(rows) if atom_holds(a,row)) for a in atoms]
        positive=sum(1<<(n-1-i) for i,row in enumerate(rows) if row[t]); universe=(1<<n)-1
        holdmask=sum(1<<(n-1-i) for i in hold);signatures=set();counts=Counter();size=0
        for size,(guards,y) in enumerate(candidate_bank(len(atoms),opt['limit'],rng),1):
            law=report['laws'][size-1];p=sets[guards[0]]
            if len(guards)==2:p=p&sets[guards[1]]
            bad=p&(positive if y==0 else universe^positive);h=(p&holdmask).bit_count();s=p.bit_count()-h
            status='REFUTED_ON_RECORD' if bad else 'VACUOUS_ON_CORPUS' if not p else 'INSUFFICIENT_SUPPORT' if s<opt['min_support'] or (hold and h==0) else 'SURVIVES_CORPUS'
            w=n-(bad&holdmask).bit_length() if bad&holdmask else n-bad.bit_length() if bad else None
            expected={'guards':list(guards),'target':y,'status':status,'support':p.bit_count(),'train_support':s,'holdout_support':h,'violations':bad.bit_count(),'counterexample':w}
            if law!=expected:return False
            counts[status]+=1;signatures.add((p,y))
        return size==len(report['laws']) and report['summary']=={'unique_rows':n,'atoms':len(atoms),'generated':size,'distinct_observed_signatures':len(signatures),'counts':dict(counts),'universal_proofs':0}
    except (KeyError,TypeError,ValueError,IndexError,OverflowError):return False
