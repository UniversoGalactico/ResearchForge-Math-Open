"""Export independently checkable *literal* statements, not Lean execution.
No user-provided code, identifiers or source strings are interpolated.
The prime-valuation reduction to divisibility is not formalized by this exporter.
"""
from __future__ import annotations
import argparse, math
from pathlib import Path
from . import api, wire

HEADER='''import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
namespace RFScientific
'''
for name,op,lemma in [('sum','+','add'),('diff','-','sub'),('prod','*','mul')]:
    HEADER+=f'''\ntheorem mod_{name} (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a {op} b) % q = (c {op} d) % q := by
  rw [Int.{lemma}_emod a b q, Int.{lemma}_emod c d q, ha, hb]\n'''

class Unsupported(ValueError):pass

def integer(n):
    if type(n) is not int or n.bit_length()>4096:raise Unsupported('integer literal budget')
    return f'({n} : Int)'

def expr(e,prefix='v',nat=False):
    k,i,j=e
    def v(n):
        if type(n) is not int or not 0<=n<=63:raise Unsupported('coordinate')
        return f'({prefix}{n} : Int)' if nat else f'{prefix}{n}'
    return v(i) if k=='x' else '('+v(i)+{'sum':' + ','diff':' - ','prod':' * '}[k]+v(j)+')'

def atom(g,y=1,prefix='v',nat=False):
    e,_,m,r=g;return f'{expr(e,prefix,nat)} % {integer(m)} {"=" if y else "≠"} {integer(r)}'

def conj(parts):return ' ∧ '.join('('+s+')' for s in parts) or 'True'

def quant(ids):return ' '.join(f'v{i}' for i in ids)

def witness(name,ids,props,values):
    return f'theorem {name} : ∃ ({quant(ids)} : Int), {conj(props)} := by\n  exact ⟨'+', '.join([*(integer(x) for x in values),'by decide'])+'⟩\n'+f'#print axioms {name}\n'

def crt_source(q,r):
    gs=q['guards'];t=q['target'];y=q['truth'];st=r['status'];ids=sorted({i for g in [*gs,t] for i in g[0][1:]});L=math.lcm(*(g[2] for g in [*gs,t]));props=[atom(g) for g in gs];goal=atom(t,y)
    if st=='REFUTED_INTEGER_SEQUENT':return witness('counterexample',ids,props+[atom(t,1-y)],[r['witness'][str(i)] for i in ids])
    vac=st=='PROVED_VACUOUS_SEQUENT'
    if st not in ('PROVED_PERIODIC_SEQUENT','PROVED_PREMISE_UNKNOWN','PROVED_VACUOUS_SEQUENT'):raise Unsupported('incomplete sequent')
    if L**len(ids)>4096:raise Unsupported('independent Lean common-period table budget (4096 assignments)')
    nm='vacuous' if vac else 'implication';target='False' if vac else goal
    lines=[f'theorem {nm} ({quant(ids)} : Int) '+ ' '.join(f'(h{j} : {p})' for j,p in enumerate(props))+f' : {target} := by']
    for i in ids:
        lines += [f'  let u{i} := (v{i} % {L}).toNat',f'  have hu{i} : (u{i} : Int) = v{i} % {L} := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))',f'  have hm{i} : u{i} ∈ List.range {L} := by','    apply List.mem_range.mpr','    apply Int.ofNat_lt.mp',f'    rw [hu{i}]','    exact Int.emod_lt_of_pos _ (by decide)']
    atoms=gs if vac else [*gs,t]
    for i in ids:
        for m in sorted({g[2] for g in atoms if i in g[0][1:]}):
            lines.append(f'  have hr{i}_{m} : v{i} % {m} = (u{i} : Int) % {m} := by rw [hu{i}, Int.emod_emod_of_dvd _ (by decide : ({m}:Int) ∣ {L})]')
    for j,g in enumerate(atoms):
        e,_,m,r0=g;k,i,l=e;pr=f'hr{i}_{m}' if k=='x' else f'mod_{k} _ _ _ _ _ hr{i}_{m} hr{l}_{m}'
        lines.append(f'  have he{j} : {expr(e)} % {m} = {expr(e,"u",True)} % {m} := {pr}')
    statement=' → '.join([f'({atom(g,1,"u",True)})' for g in gs]+['False' if vac else f'({atom(t,y,"u",True)})'])
    table=f'decide ({statement})'
    for i in reversed(ids):table=f'(List.range {L}).all (fun u{i} => {table})'
    lines.append(f'  have hc : {table} = true := by decide');last='hc'
    for j,i in enumerate(ids):lines.append(f'  have ht{j} := List.all_eq_true.mp {last} u{i} hm{i}');last=f'ht{j}'
    if not vac:lines.append(f'  rw [he{len(gs)}]')
    lines.append(f'  exact (of_decide_eq_true {last})'+''.join(f' (he{j}.symm.trans h{j})' for j in range(len(gs))))
    lines.append(f'#print axioms {nm}');out='\n'.join(lines)+'\n'
    if st=='PROVED_PERIODIC_SEQUENT':out+=witness('premise_nonempty',ids,props,[r['premise_witness'][str(i)] for i in ids])
    return out

def linear_expr(cs):return '('+' + '.join(integer(c)+f' * v{i}' for i,c in enumerate(cs) if c) + ')' if any(cs) else '(0 : Int)'
def row(r):return f'{linear_expr(r[:-1])} ≥ {integer(r[-1])}'
def theorem(name,ids,props,goal):
    return f'theorem {name} ({quant(ids)} : Int) '+ ' '.join(f'(h{j} : {p})' for j,p in enumerate(props))+f' : {goal} := by\n  omega\n#print axioms {name}\n'

def valuation_source(q,r,sharp=False):
    d=q['variables'];ids=list(range(d+1));props=[f'v{i} ≥ 0' for i in range(d)]+[f'v{d} ≥ 1']+[f'{linear_expr(p[:-1]+[-p[-1]])} ≥ 0' for p in q['premises']];st=r['status']
    if st in ('PROVED_VACUOUS_DIVISIBILITY','VACUOUS_PREMISES'):return theorem('valuation_vacuous',ids,props,'False')
    if sharp:
        if st!='SHARP':raise Unsupported('incomplete optimum')
        n,k=r['optimal_rational'];expr0=linear_expr([k*c for c in q['product']]+[-n]);return theorem('valuation_lower_bound',ids,props,expr0+' ≥ 0')+witness('valuation_equality',ids,props+[expr0+' = 0'],r['sharpness_valuation'])
    goal=linear_expr(q['goal'][:-1]+[-q['goal'][-1]])
    if st=='PROVED_ALL_MODULI':return theorem('valuation_implication',ids,props,goal+' ≥ 0')
    if st=='REFUTED_UNIVERSAL_DIVISIBILITY':return witness('valuation_counterexample',ids,props+[goal+' < 0'],r['valuation'])
    raise Unsupported('incomplete valuation')

def cut_source(entry,i):
    s=entry['sequent'];r=entry['result'];ids=list(range(s['variables']));props=[row(a) for a in s['assumptions']]
    if entry['arithmetic_verified'] is not True or len(s['goals'])!=1:raise Unsupported('single goal verified linear sequent required')
    if r['status']=='PROVED':
        # Replay the actual integer proof tree as individual Lean obligations.
        # omega justifies each literal cut, not the original feature semantics.
        name=f'linear_{i}';goal=row(s['goals'][0]);g=s['goals'][0];neg=[-a for a in g[:-1]]+[1-g[-1]]
        lines=[f'theorem {name} ({quant(ids)} : Int) '+' '.join(f'(h{j} : {p})' for j,p in enumerate(props))+f' : {goal} := by','  by_cases hg : '+goal,'  · exact hg','  · have hneg : '+row(neg)+' := by omega','    exfalso'];count=0
        def emit(tree,indent):
            nonlocal count
            for cut in tree['cuts']:
                count+=1
                if count>4096:raise Unsupported('Lean cut count budget')
                lines.append(indent+f'have hcut{count} : '+row(cut['row'])+' := by omega')
            end=tree['end']
            if 'contradiction' in end:lines.append(indent+'omega');return
            count+=1;tag=count;j=end['variable'];b=end['floor']
            lines.append(indent+f'by_cases hs{tag} : v{j} ≤ {integer(b)}')
            lines.append(indent+'· ');a=len(lines)-1;emit(end['left'],indent+'  ');lines[a]+=lines.pop(a+1).lstrip()
            lines.append(indent+'· ');a=len(lines)-1;emit(end['right'],indent+'  ');lines[a]+=lines.pop(a+1).lstrip()
        emit(r['proof'],'    ');return '\n'.join(lines)+f'\n#print axioms {name}\n'
    if r['status']=='REFUTED':return witness(f'linear_counterexample_{i}',ids,props+['¬ ('+row(s['goals'][0])+')'],r['witness'])
    raise Unsupported('incomplete linear sequent')

def export(request,report,*,seconds=30,memory_mib=768):
    v=api.verify(request,report,seconds=seconds,memory_mib=memory_mib)
    if v.get('verified') is not True:raise Unsupported('native certificate not verified')
    mode=report['mode'];r=report['result']
    if mode=='crt':s=crt_source(request,r);scope='literal integer congruence sequent'
    elif mode in ('valuation','sharp'):s=valuation_source(request,r,mode=='sharp');scope='literal valuation inequalities ONLY; divisibility reduction not formalized'
    elif mode=='prove':s=cut_source(r,0);scope='literal integer linear sequent ONLY; feature translation not formalized'
    elif mode=='prove-batch':
        if not r['results'] or len(r['results'])>100:raise Unsupported('empty or excessive batch')
        s='\n'.join(cut_source(e,i) for i,e in enumerate(r['results']));scope='literal integer linear sequents ONLY; feature translation not formalized'
    else:raise Unsupported('mode not supported by independent Lean exporter')
    return '-- SOURCE ONLY: not kernel checked. Scope: '+scope+'\n'+HEADER+'\n'+s+'\nend RFScientific\n'

def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math science-lean',description='Generate independent Lean source, never execute it.');p.add_argument('request',type=Path);p.add_argument('report',type=Path);p.add_argument('--output',type=Path,required=True);p.add_argument('--seconds',type=float,default=30);p.add_argument('--memory-mib',type=int,default=768);a=p.parse_args(argv)
    try:
        source=export(wire.load(a.request),wire.load(a.report,report=True),seconds=a.seconds,memory_mib=a.memory_mib);wire.exclusive_write(a.output,source.encode());print('SOURCE_GENERATED_NOT_KERNEL_CHECKED');return 0
    except (OSError,ValueError,TypeError,KeyError,IndexError) as e:print('Source not generated: '+str(e));return 2
if __name__=='__main__':raise SystemExit(main())
