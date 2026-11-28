"""Lean 4 core export of verified nonvacuous literal modular implications.
Uses actual integer congruence lemmas and finite local tables, not an axiom
for CRT or a trusted Python oracle. No native_decide or sorry.
"""
from math import prod
from . import crt as C

HEADER='''import Init
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option linter.unusedVariables false
namespace RF281CRT

theorem projectMod (x r m q : Int) (h : x % m = r) (hq : q ∣ m) : x % q = r % q := by
  rw [← Int.emod_emod_of_dvd x hq, h]
'''
for name,op,lemma in [('sum','+','add'),('diff','-','sub'),('prod','*','mul')]:
    HEADER+=f'''\ntheorem mod_{name} (a b c d q : Int) (ha : a % q = c % q) (hb : b % q = d % q) :
    (a {op} b) % q = (c {op} d) % q := by
  rw [Int.{lemma}_emod a b q, Int.{lemma}_emod c d q, ha, hb]
'''

def expr(e,prefix='v',nat=False):
    k,i,j=e
    def v(n):return f'({prefix}{n} : Int)' if nat else f'{prefix}{n}'
    return v(i) if k=='x' else '('+v(i)+{'sum':' + ','diff':' - ','prod':' * '}[k]+v(j)+')'

def pred(g,y=1,prefix='v',nat=False):
    e,_,m,r=g;return f'{expr(e,prefix,nat)} % {m} {"=" if y else "≠"} {r}'

def local(name,vs,rs,gs,t,y):
    if t is None or prod(rs)>20000:raise ValueError('local Lean table budget')
    lines=[f'theorem {name} ({" ".join(f"v{i}" for i in vs)} : Int) '+ ' '.join(f'(h{j} : {pred(g)})' for j,g in enumerate(gs))+f' : {pred(t,y)} := by']
    for i,R in zip(vs,rs):
        lines += [f'  let u{i} := (v{i} % {R}).toNat',f'  have hu{i} : (u{i} : Int) = v{i} % {R} := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))',f'  have hm{i} : u{i} ∈ List.range {R} := by', '    apply List.mem_range.mpr','    apply Int.ofNat_lt.mp',f'    rw [hu{i}]','    exact Int.emod_lt_of_pos _ (by decide)']
    for i,R in zip(vs,rs):
        for m in sorted({g[2] for g in [*gs,t] if i in C.coords(g)}):
            lines.append(f'  have hr{i}_{m} : v{i} % {m} = (u{i} : Int) % {m} := by rw [hu{i}, Int.emod_emod_of_dvd _ (by decide : ({m}:Int) ∣ {R})]')
    for j,g in enumerate([*gs,t]):
        e,_,m,r=g;k,i,l=e
        proof=f'hr{i}_{m}' if k=='x' else f'mod_{k} _ _ _ _ _ hr{i}_{m} hr{l}_{m}'
        lines.append(f'  have he{j} : {expr(e)} % {m} = {expr(e,"u",True)} % {m} := {proof}')
    statement=' → '.join([f'({pred(g,1,"u",True)})' for g in gs]+[f'({pred(t,y,"u",True)})'])
    table=f'decide ({statement})'
    for i,R in reversed(list(zip(vs,rs))):table=f'(List.range {R}).all (fun u{i} => {table})'
    lines.append(f'  have hc : {table} = true := by decide')
    last='hc'
    for j,i in enumerate(vs):
        lines.append(f'  have ht{j} := List.all_eq_true.mp {last} u{i} hm{i}');last=f'ht{j}'
    lines.append(f'  rw [he{len(gs)}]')
    lines.append(f'  exact (of_decide_eq_true {last})'+''.join(f' (he{j}.symm.trans h{j})' for j in range(len(gs))))
    return '\n'.join(lines)

def sequent(name,guards,target,y,report):
    if report['status']!='PROVED_PERIODIC_SEQUENT' or not C.verify(guards,target,y,report):raise ValueError('not verified nonvacuous proof')
    gs,t,spec=C.setup(guards,target);out=[];calls=[];vs=sorted({i for g in (*gs,t) for i in C.coords(g)})
    for j,((p,ids,rs,ag,tg),part) in enumerate(zip(spec,report['components'])):
        if tg is None:continue
        if y==0 and part['possible'].get('1')!='UNSAT':continue
        if y==1 and part['possible'].get('0')!='UNSAT':raise ValueError('missing local proof')
        nm=f'{name}_local{j}';out.append(local(nm,ids,rs,ag,tg,y));args=[]
        for g in ag:
            i=next(i for i,a in enumerate(gs) if C.split(a).get(p)==g)
            e,_,m,r=gs[i];q=g[2]
            args.append(f'(projectMod {expr(e)} {r} {m} {q} h{i} (by decide))')
        calls.append((tg,f'{nm} '+ ' '.join(f'v{i}' for i in ids)+' '+' '.join(args)))
        if y==0:break
    if not calls:raise ValueError('no target components')
    lines=[f'theorem {name} ({" ".join(f"v{i}" for i in vs)} : Int) '+ ' '.join(f'(h{j} : {pred(g)})' for j,g in enumerate(gs))+f' : {pred(t,y)} := by']
    if y==0:
        tg,call=calls[0];e,_,m,r=t
        lines+=['  intro ht',f'  exact ({call}) (projectMod {expr(e)} {r} {m} {tg[2]} ht (by decide))']
    else:
        e,_,m,r=t
        for j,(tg,call) in enumerate(calls):
            q=tg[2];lines += [f'  have hlocal{j} : {pred(tg)} := {call}', f'  have hrem{j} : ({expr(e)} % {m}) % {q} = {tg[3]} := by rw [Int.emod_emod_of_dvd _ (by decide : ({q}:Int) ∣ {m}), hlocal{j}]']
        lines += [f'  have hlo : 0 ≤ {expr(e)} % {m} := Int.emod_nonneg _ (by decide)',f'  have hhi : {expr(e)} % {m} < {m} := Int.emod_lt_of_pos _ (by decide)','  omega']
    out.append('\n'.join(lines));out.append(f'#print axioms {name}');return '\n\n'.join(out)

def source(records,max_laws=128):
    if len(records)>max_laws:raise ValueError('Lean law budget')
    return HEADER+'\n\n'+'\n\n'.join(sequent(f'law_{j}',r['guards'],r['target'],r['truth'],r['result']) for j,r in enumerate(records))+'\nend RF281CRT\n'
