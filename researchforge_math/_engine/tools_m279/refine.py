"""Counterexample-guided generation of stronger three-guard laws.
Only the training split is used to select parents and additional guards.
Holdout is a retrospective audit here: base campaign has already seen it.
"""
from collections import Counter
import random
from . import campaign as C

def propose(q,base,max_parents=100,max_new=5000,per_parent=40):
    if any(type(v)is not int or not 1<=v<=cap for v,cap in [(max_parents,500),(max_new,20000),(per_parent,100)]):raise ValueError('refinement caps')
    names,rows,t,opt=C.parse(q);n=len(rows);atoms=C.atom_bank(len(names),t,opt);masks=C.masks_for(atoms,rows)
    whole=(1<<n)-1;hold=sum(1<<i for i in base['holdout_indices']);train=whole^hold
    truth=sum(1<<i for i,row in enumerate(rows) if row[t]);parents=[]
    for i,law in enumerate(base['laws']):
        if len(law['guards'])!=2:continue
        p=masks[law['guards'][0]]&masks[law['guards'][1]]&train
        y=truth if law['target']==1 else whole^truth
        good=(p&y).bit_count();bad=(p&~y).bit_count()
        if good>=opt['min_support'] and bad>0:parents.append((-good,bad,i))
    # All parent selection and candidate scoring below use training rows only.
    parents.sort();seen=set();out=[]
    for _,_,i in parents[:max_parents]:
        law=base['laws'][i];g=law['guards'];y=law['target'];p=masks[g[0]]&masks[g[1]]&train;right=truth if y==1 else whole^truth
        good=p&right;bad=p&~right;rank=[]
        for k,m in enumerate(masks):
            if k in g or m&bad:continue
            count=(m&good).bit_count()
            if count>=opt['min_support']:rank.append((-count,k))
        rank.sort();signatures=set();added=0
        for _,k in rank:
            signature=masks[k]&p
            if signature in signatures:continue
            signatures.add(signature);guards=tuple(sorted([*g,k]));key=(guards,y)
            if key in seen:continue
            seen.add(key);out.append((guards,y,i));added+=1
            if len(out)>=max_new:return out
            if added>=per_parent:break
    return out

def run(q,base,max_parents=100,max_new=5000,per_parent=40):
    if not C.verify(q,base):raise ValueError('parent campaign must replay')
    names,rows,t,opt=C.parse(q);n=len(rows);atoms=C.atom_bank(len(names),t,opt);masks=C.masks_for(atoms,rows)
    whole=(1<<n)-1;hold=sum(1<<i for i in base['holdout_indices']);train=whole^hold;truth=sum(1<<i for i,row in enumerate(rows) if row[t]);laws=[]
    for guards,y,parent in propose(q,base,max_parents,max_new,per_parent):
        p=whole
        for g in guards:p&=masks[g]
        bad=p&(truth if y==0 else whole^truth);w=C.first(bad&hold) if bad&hold else C.first(bad)
        laws.append({'guards':list(guards),'target':y,'parent':parent,'status':'REFUTED_ON_HOLDOUT' if bad else 'SURVIVES_CORPUS' if p&hold else 'NO_HOLDOUT_SUPPORT','support':p.bit_count(),'holdout_support':(p&hold).bit_count(),'violations':bad.bit_count(),'counterexample':w})
    return {'schema':'rf.m279.refine.v1','scope':'record_evidence_only_holdout_not_fresh','base_sha256':C.digest(base),'limits':[max_parents,max_new,per_parent],'laws':laws,'summary':dict(Counter(l['status'] for l in laws))}

def verify(q,base,r):
    try:
        if not C.verify(q,base) or r['schema']!='rf.m279.refine.v1' or r['scope']!='record_evidence_only_holdout_not_fresh' or r['base_sha256']!=C.digest(base):return False
        names,rows,t,opt=C.parse(q);atoms=C.atom_bank(len(names),t,opt);hold=set(base['holdout_indices']);expected=propose(q,base,*r['limits']);laws=r['laws']
        if len(expected)!=len(laws):return False
        for (g,y,parent),law in zip(expected,laws):
            p=[i for i,row in enumerate(rows) if all(C.atom_holds(atoms[j],row) for j in g)];bad=[i for i in p if rows[i][t]!=y];hs=sum(i in hold for i in p)
            if any(i not in hold for i in bad):return False
            wanted={'guards':list(g),'target':y,'parent':parent,'status':'REFUTED_ON_HOLDOUT' if bad else 'SURVIVES_CORPUS' if hs else 'NO_HOLDOUT_SUPPORT','support':len(p),'holdout_support':hs,'violations':len(bad),'counterexample':min(bad) if bad else None}
            if law!=wanted:return False
        return r['summary']==dict(Counter(l['status'] for l in laws))
    except (ValueError,TypeError,IndexError,KeyError):return False
