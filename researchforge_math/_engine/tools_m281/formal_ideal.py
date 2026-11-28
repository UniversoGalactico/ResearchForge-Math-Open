"""Lean export of exact polynomial identities and multiplier-one divisibility.
The exceptional-prime cancellation bridge is separately mathematical, not
claimed as Lean-checked. Bounded source generation; no user source execution.
"""
from . import ideal_divisibility as I

def times(xs):return '('+' * '.join(xs)+')' if xs else '(1 : Int)'
def add(xs):return '('+' + '.join(xs)+')' if xs else '(0 : Int)'
def power(x,e):return x if e==1 else f'({x} ^ {e})'
def mono(e):return times([power(f'x{i}',v) for i,v in enumerate(e) if v])
def expr(p):return add([times([f'({c} : Int)',mono(e)]) for e,c in sorted(p.items())])
def term(t,replacements):return times([f'({t["coefficient"]} : Int)',mono(t['monomial']),*(power(replacements[i],v) for i,v in enumerate(t['premise_powers']) if v)])
def source(records):
    if type(records) is not list or len(records)>32:raise ValueError('Lean ideal export budget')
    lines=['import Init','set_option maxRecDepth 100000','set_option maxHeartbeats 0','set_option linter.unusedVariables false','namespace RF281Ideal'];expected=[]
    for j,z in enumerate(records):
        q=z['request'];r=z['report'];d,ps,g,e,D,extra=I.parse(q)
        if not I.verify(q,r):raise ValueError('invalid ideal certificate')
        ids=[a for a in r['identities'] if a['status']=='IDENTITY'];xs=' '.join(f'x{i}' for i in range(d));psx=[expr(f) for f,_ in ps];gx=expr(g)
        for h,a in enumerate(ids):
            ts=a['terms'];c=a['multiplier'];nm=f'identity_{j}_{h}';rhs=add([term(t,psx) for t in ts]);lhs=times([f'({c} : Int)',gx]);lines += [f'theorem {nm} ({xs} : Int) : {lhs} = {rhs} := by','  grind',f'#print axioms {nm}'];expected.append('RF281Ideal.'+nm)
        direct=next((a for a in ids if a['multiplier']==1),None)
        if direct is None:continue
        ts=direct['terms'];nm=f'divisibility_{j}';decl=' '.join(f'(h{i} : m ^ {w} ∣ {p})' for i,((_,w),p) in enumerate(zip(ps,psx)));lines.append(f'theorem {nm} (m {xs} : Int) {decl} : m ^ {e} ∣ {gx} := by')
        for i,((f,w),p) in enumerate(zip(ps,psx)):
            lines += [f'  let f{i} : Int := {p}',f'  have hh{i} : m ^ {w} ∣ f{i} := h{i}',f'  obtain ⟨u{i}, hu{i}⟩ := hh{i}']
        # Use explicit congrArg at each premise factor, so a premise that is
        # literally x0 cannot accidentally rewrite the monomial multiplier.
        terms=[];witness=[];allf=[f'f{i}' for i in range(len(ps))]
        for tix,t in enumerate(ts):
            reps=allf[:];t0=term(t,reps);w=times([f'({t["coefficient"]} : Int)',mono(t['monomial']),f'm ^ {t["weight"]-e}',*(power(f'u{i}',a) for i,a in enumerate(t['premise_powers']) if a)])
            terms.append(t0);witness.append(w);lines.append(f'  have ht{tix} : {t0} = m ^ {e} * {w} := by');lines.append('    calc');first=True
            for i,a in enumerate(t['premise_powers']):
                if not a:continue
                lam=reps[:];lam[i]='z';old=term(t,reps);reps[i]=f'(m ^ {ps[i][1]} * u{i})';new=term(t,reps)
                lines.append(f'      {old if first else "_"} = {new} := congrArg (fun z : Int => {term(t,lam)}) hu{i}');first=False
            lines.append(f'      {t0 if first else "_"} = m ^ {e} * {w} := by grind')
        lines += [f'  refine ⟨{add(witness)}, ?_⟩','  calc',f'    {gx} = {add(terms)} := by']
        if ps:lines.append('      dsimp ['+', '.join(allf)+']')
        lines.append('      <;> grind' if ps else '      grind')
        current=terms[:]
        for i,w in enumerate(witness):
            lam=current[:];lam[i]='z';current[i]=f'(m ^ {e} * {w})';lines.append(f'    _ = {add(current)} := congrArg (fun z : Int => {add(lam)}) ht{i}')
        lines.append(f'    _ = m ^ {e} * {add(witness)} := by grind');lines.append(f'#print axioms {nm}');expected.append('RF281Ideal.'+nm)
    return '\n'.join([*lines,'end RF281Ideal','']),expected
