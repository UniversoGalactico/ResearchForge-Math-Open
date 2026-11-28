"""Export exact valuation-bank certificates to Lean 4 core.
The generated theorem is about literal integer valuation inequalities and the
bitwise closure of their truth patterns, NOT a formalization of number theory's
prime-factorization bridge. No Mathlib dependency, no sorry or native_decide.
"""
from . import boolean_divisibility as B

def nat_list(xs):return '['+', '.join(map(str,xs))+']'
def expr(a):return '('+' + '.join([f'({c} : Int) * v{i}' for i,c in enumerate(a[:-1]) if c]+[f'(-{a[-1]} : Int) * t'])+')'
def source(q,r):
    d,atoms=B.parse(q);local,glob=B.recover(q,r,True);k=len(atoms)
    # Core-only export is deliberately limited; larger verified banks stay arithmetic-only.
    if d>5 or k>10 or len(glob)>128 or len(r['entries'])>512:raise ValueError('Lean export bounds')
    entries={tuple(e['prefix']):e for e in r['entries']};vs=' '.join(f'v{i}' for i in range(d));args=vs+' t';decl=f'({args} : Int)';xs=[expr(a) for a in atoms]
    lines=['import Init','set_option maxRecDepth 100000','set_option maxHeartbeats 0','namespace RF281Bank',
           f'def localMasks : List Nat := {nat_list(sorted(local))}',f'def globalMasks : List Nat := {nat_list(sorted(glob))}',
           f'def truthMask {decl} : Nat := '+' + '.join(f'(if 0 ≤ {x} then {1<<i} else 0)' for i,x in enumerate(xs)),
           f'theorem local_complete {decl} '+ ' '.join(f'(hv{i} : 0 ≤ v{i})' for i in range(d))+' (ht : 1 ≤ t) :',
           f'    truthMask {args} ∈ localMasks := by']
    def visit(p,indent):
        pad=' '*indent;e=entries.get(tuple(p))
        if e:
            if e['status']=='UNSAT':lines.append(pad+'exfalso');lines.append(pad+'omega')
            else:lines.append(pad+'simp only [truthMask, '+', '.join(f'ite_eq_{"left" if b else "right"} h{i}' for i,b in enumerate(p))+'] <;> decide')
            return
        i=len(p);lines.append(pad+f'by_cases h{i} : 0 ≤ {xs[i]}')
        lines.append(pad+'·');visit(p+[1],indent+2)
        lines.append(pad+'·');visit(p+[0],indent+2)
    visit([],2)
    lines += ['','theorem local_in_global (x : Nat) (hx : x ∈ localMasks) : x ∈ globalMasks := by',
        '  have hc : localMasks.all (fun a => globalMasks.contains a) = true := by decide',
        '  exact List.contains_iff_mem.mp (List.all_eq_true.mp hc x hx)',
        '', 'theorem global_closed (x y : Nat) (hx : x ∈ globalMasks) (hy : y ∈ globalMasks) : (x &&& y) ∈ globalMasks := by',
        '  have hc : globalMasks.all (fun a => globalMasks.all (fun b => globalMasks.contains (a &&& b))) = true := by decide',
        '  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hc x hx) y hy)',
        '', 'theorem product_masks_complete (start : Nat) (hs : start ∈ localMasks) (tail : List Nat)',
        '    (ht : ∀ x, x ∈ tail → x ∈ localMasks) : tail.foldl Nat.land start ∈ globalMasks := by',
        '  have hg : start ∈ globalMasks := local_in_global start hs',
        '  clear hs', '  induction tail generalizing start with', '  | nil => exact hg', '  | cons x xs ih =>',
        '    apply ih (start &&& x)', '    · exact (fun y hy => ht y (by simp [hy]))',
        '    · exact global_closed start x hg (local_in_global x (ht x (by simp)))']
    for mask,v in sorted(local.items()):
        vals=' '.join(f'({x} : Int)' for x in v)
        lines.append(f'theorem witness_{mask} : truthMask {vals} = {mask} := by decide')
    lines.extend(['#print axioms local_complete','#print axioms local_in_global','#print axioms global_closed','#print axioms product_masks_complete',*(f'#print axioms witness_{m}' for m in sorted(local)),'end RF281Bank',''])
    return '\n'.join(lines)
