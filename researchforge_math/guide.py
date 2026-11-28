"""Offline beginner workspace: a bounded, explicit divisibility language.
No eval, no general natural-language translation, no new mathematical oracle.
"""
from __future__ import annotations
import argparse
from pathlib import Path
import re
import sys
from . import api, wire

SCHEMA='rf.guide.session.v1'
MAX_SESSION=4*1024*1024
MAX_ATOMS=6
TOKEN=re.compile(r'\s*(=>|\!\||[()|*^+\-−∣∤⇒→∧∨¬·×²³]|[0-9]+|[A-Za-z]+)')
ALIASES={'∣':'|','∤':'!|','⇒':'=>','→':'=>','∧':'and','∨':'or','¬':'not','·':'*','×':'*','o':'or','no':'not','−':'-'}
PRESETS=(
 ('product','m | x*y => (m | x or m | y)', 'Divisibilidad de un producto', 'Product divisibility'),
 ('true','m | x => m | x*y', 'Una implicación verdadera', 'A true implication'),
 ('powers','m | x^2 => m | x', 'Una trampa con cuadrados', 'A trap with squares'),
 ('power-two','(m | x and m | y) => m^2 | x*y', 'Combinar dos divisibilidades', 'Combine two divisibility facts'),
 ('deep','(m !| x^2 and m !| y^2 and m^2 | x*y^2 and m^3 !| x^2*y^2) => m^3 !| x^3*y', 'Refutación profunda (módulo 480)', 'Deep refutation (modulus 480)'),
 ('vacuous','(m | x and m !| x) => m | y', 'Premisa imposible', 'Impossible premise'),
 ('sum','(m | x and m | y) => m | x+y', 'Sumar divisibilidades', 'Add divisibility facts'),
 ('affine-false','(m | x+y and m | x-y) => m | x', 'Cancelar factores puede fallar', 'Cancellation can fail'),
 ('affine-impossible','(m | x and m | x-1) => m | y', 'Sistema afín incompatible', 'Inconsistent affine system'),
)

class ClaimError(ValueError):
    def __init__(self,code,pos=0):
        self.code=code;self.pos=pos;super().__init__(f'{code} (character {pos+1})')

ERRORS={
 'length':('Escribí entre 1 y 512 caracteres.','Enter 1 to 512 characters.'),
 'token':('Símbolo desconocido. Usá m, x, y, z, |, !|, ^, *, +, -, and, or, not, => y paréntesis.','Unknown symbol. Use m, x, y, z, |, !|, ^, *, +, -, and, or, not, => and parentheses.'),
 'expected':('Falta un símbolo o hay una palabra inesperada.','Missing symbol or unexpected word.'),
 'power':('Las potencias deben ser enteros de 1 a 6.','Powers must be integers from 1 to 6.'),
 'atoms':('El asistente admite como máximo seis predicados distintos.','The guide supports at most six distinct predicates.'),
 'nesting':('Demasiados niveles de paréntesis o negaciones.','Too many levels of parentheses or negations.'),
 'variable':('Usá x, y, z o un entero después de |.','Use x, y, z or an integer after |.'),
 'coefficient':('Los coeficientes deben estar entre -64 y 64.','Coefficients must be between -64 and 64.'),
 'mixed':('Este asistente admite monomios de coeficiente ±1 o formas afines, no una mezcla no lineal. Probá los modos avanzados.','The guide supports coefficient ±1 monomials or affine forms, not mixed nonlinear expressions. Try the advanced modes.'),
 'trailing':('Quedó una parte sin interpretar. Revisá los operadores.','Some input was not interpreted. Check the operators.'),
}

def msg(lang,es,en):return es if lang=='es' else en

def error_text(error,lang):
    if isinstance(error,ClaimError):return msg(lang,*ERRORS[error.code])+f' ({msg(lang,"posición","position")} {error.pos+1})'
    if isinstance(error,FileExistsError):return msg(lang,'El archivo ya existe. Elegí otro nombre.','That file already exists. Choose a new name.')
    if isinstance(error,PermissionError):return msg(lang,'No hay permiso para leer o guardar ese archivo.','Permission denied reading or saving that file.')
    if isinstance(error,FileNotFoundError):return msg(lang,'No se encontró el archivo.','File not found.')
    return msg(lang,'No se pudo completar la operación. Comprobá la entrada, la integridad y los límites de recursos.','The operation could not complete. Check the input, integrity, and resource limits.')

class Parser:
    def __init__(self,text):
        if type(text) is not str or not 1<=len(text.strip())<=512 or len(text)>512:raise ClaimError('length')
        self.tokens=[];i=0
        while i<len(text):
            if not text[i:].strip():break
            t=TOKEN.match(text,i)
            if not t:raise ClaimError('token',i)
            v=t[1];pos=t.start(1)
            if v in ('²','³'):self.tokens.extend([('^',pos),('2' if v=='²' else '3',pos)])
            else:self.tokens.append((ALIASES.get(v,v),pos))
            i=t.end()
        self.tokens.append(('',len(text)));self.i=0;self.atoms=[]
    def peek(self):return self.tokens[self.i][0]
    def pos(self):return self.tokens[self.i][1]
    def eat(self,t):
        if self.peek()==t:self.i+=1;return True
        return False
    def expect(self,t):
        if not self.eat(t):raise ClaimError('expected',self.pos())
    def guard(self,d):
        if d>12:raise ClaimError('nesting',self.pos())
    def power(self):
        if not self.eat('^'):return 1
        s=self.peek()
        if s not in '1 2 3 4 5 6'.split():raise ClaimError('power',self.pos())
        self.i+=1;return int(s)
    def term(self):
        powers=[0,0,0];coef=1
        while True:
            v=self.peek()
            if v in ('x','y','z'):
                self.i+=1;j='xyz'.index(v);powers[j]+=self.power()
                if powers[j]>6:raise ClaimError('power',self.pos())
            elif v.isascii() and v.isdigit():
                if len(v)>2 or int(v)>64:raise ClaimError('coefficient',self.pos())
                self.i+=1;coef*=int(v)
                if coef>64:raise ClaimError('coefficient',self.pos())
            else:raise ClaimError('variable',self.pos())
            if not self.eat('*'):break
        return tuple(powers),coef
    def polynomial(self):
        # Only an optional outer parenthesis after the divisibility bar is
        # accepted. No implicit multiplication, exponent of sums, or eval.
        wrapped=self.eat('(');terms={};sign=-1 if self.eat('-') else (1 if not self.eat('+') else 1)
        for i in range(12):
            exp,c=self.term();terms[exp]=terms.get(exp,0)+sign*c
            if self.eat('+'):sign=1
            elif self.eat('-'):sign=-1
            else:break
        else:raise ClaimError('length',self.pos())
        if wrapped:self.expect(')')
        out=tuple((exp,c) for exp,c in sorted(terms.items(),reverse=True) if c)
        if any(abs(c)>64 for _,c in out):raise ClaimError('coefficient',self.pos())
        # Divisibility by positive m^p is invariant under global negation.
        if out and out[0][1]<0:out=tuple((exp,-c) for exp,c in out)
        return out
    def atom(self):
        self.expect('m');p=self.power();neg=self.eat('!|')
        if not neg:self.expect('|')
        a=(self.polynomial(),p)
        if a not in self.atoms:
            if len(self.atoms)>=MAX_ATOMS:raise ClaimError('atoms',self.pos())
            self.atoms.append(a)
        n=self.atoms.index(a)
        return ['not',n] if neg else n
    def unary(self,d):
        self.guard(d)
        if self.eat('not'):return ['not',self.unary(d+1)]
        if self.eat('('):
            f=self.implication(d+1);self.expect(')');return f
        return self.atom()
    def chain(self,op,sub,d):
        a=[sub(d)]
        while self.eat(op) or (op=='and' and self.eat('y')):
            if len(a)>=32:raise ClaimError('length',self.pos())
            a.append(sub(d))
        return a[0] if len(a)==1 else [op,*a]
    def conj(self,d):return self.chain('and',self.unary,d)
    def disj(self,d):return self.chain('or',self.conj,d)
    def implication(self,d):
        self.guard(d);a=self.disj(d)
        return ['implies',a,self.implication(d+1)] if self.eat('=>') else a
    def parse(self):
        f=self.implication(0)
        if self.peek():raise ClaimError('trailing',self.pos())
        def depth(node):return 0 if type(node) is int else 1+max(depth(a) for a in node[1:])
        if depth(f)>28:raise ClaimError('nesting',self.pos())
        d=max((j+1 for terms,p in self.atoms for exp,c in terms for j in range(3) if exp[j]),default=1)
        monomial=all(len(terms)==1 and terms[0][1]==1 for terms,p in self.atoms)
        affine=all(sum(exp)<=1 for terms,p in self.atoms for exp,c in terms)
        if monomial:
            kind='divisibility';atoms=[list(terms[0][0][:d])+[p] for terms,p in self.atoms]
        elif affine:
            kind='weighted';atoms=[]
            for terms,p in self.atoms:
                form=[0]*(d+1)
                for exp,c in terms:
                    j=next((j for j,e in enumerate(exp) if e),d);form[j]=c
                atoms.append({'form':form,'power':p})
        else:raise ClaimError('mixed',self.pos())
        return {'kind':kind,'request':{'variables':d,'atoms':atoms},'queries':[f]+([['not',f[1]]] if isinstance(f,list) and f[0]=='implies' else []),'concepts':[], 'options':{'max_laws':12,'top':5,'max_candidates':3000,'basis':True,'ranked':kind=='divisibility'}}

def compile_claim(text):return Parser(text).parse()

def atom_text(a):
    def factor(v,p):return v+(f'^{p}' if p!=1 else '')
    if type(a) is dict:
        terms=[]
        for v,c in zip([*'xyz'[:len(a['form'])-1],''],a['form']):
            if not c:continue
            term=(str(abs(c))+'*' if abs(c)!=1 else '')+v if v else str(abs(c))
            terms.append(('-' if c<0 else '+',term))
        expr=''.join((('-' if sign=='-' else '') if i==0 else ' '+sign+' ')+term for i,(sign,term) in enumerate(terms)) or '0'
        return factor('m',a['power'])+' | '+expr
    return factor('m',a[-1])+' | '+('*'.join(factor(v,p) for v,p in zip('xyz',a[:-1]) if p) or '1')

def formula_text(f,atoms):
    if type(f) is int:return atom_text(atoms[f])
    if f[0]=='not':return 'not ('+formula_text(f[1],atoms)+')'
    op={'and':' and ','or':' or ','implies':' => '}[f[0]]
    return '('+op.join(formula_text(x,atoms) for x in f[1:])+')'

def atom_value(a,m,xs):
    from math import prod
    if type(a) is dict:return sum(x*c for x,c in zip(xs,a['form'][:-1]))+a['form'][-1],m**a['power']
    return prod(x**p for x,p in zip(xs,a[:-1])),m**a[-1]

def evaluate_pattern(f,pattern):
    if type(f) is int:return bool(pattern>>f&1)
    if f[0]=='not':return not evaluate_pattern(f[1],pattern)
    if f[0]=='implies':return not evaluate_pattern(f[1],pattern) or evaluate_pattern(f[2],pattern)
    vals=(evaluate_pattern(x,pattern) for x in f[1:]);return all(vals) if f[0]=='and' else any(vals)

def evaluate(f,m,xs,atoms):
    pattern=sum(1<<i for i,a in enumerate(atoms) if (lambda v:v[0]%v[1]==0)(atom_value(a,m,xs)))
    return evaluate_pattern(f,pattern)

def compact_int(n,lang):
    return str(n) if n.bit_length()<=2048 else msg(lang,f'[entero de {n.bit_length()} bits]',f'[integer of {n.bit_length()} bits]')

def pattern_explanation(q,r,lang):
    tr=lambda es,en:msg(lang,es,en)
    bank=r['bank'];a=q['request']['atoms'];f=q['queries'][0]
    if bank['status']!='COMPLETE':return []
    patterns=bank['global_patterns'] if q['kind']=='divisibility' else bank['patterns']
    if any(type(p) is not int or not 0<=p<2**len(a) for p in patterns):raise ValueError('invalid truth patterns')
    wrong=sum(not evaluate_pattern(f,p) for p in patterns)
    lines=['',tr('Por qué el certificado decide esta afirmación:','Why the certificate decides this claim:'),tr('El banco exacto clasificó todos los patrones de verdad realizables de estos predicados.','The exact bank classified all realizable truth patterns of these predicates.'),tr('Patrones realizables: ','Realizable patterns: ')+f'{len(patterns)}/{2**len(a)}',tr('Patrones que falsan la afirmación: ','Patterns falsifying the claim: ')+str(wrong)]
    if isinstance(f,list) and f[0]=='implies':
        support=sum(evaluate_pattern(f[1],p) for p in patterns)
        lines.append(tr('Patrones que cumplen la premisa: ','Patterns satisfying the premise: ')+str(support))
        lines.append(tr('Una implicación falla solo cuando su premisa es verdadera y su conclusión falsa.','An implication fails only when its premise is true and its conclusion false.'))
    lines.append(tr('No es un recuento de números probados. La cobertura universal procede del certificado del motor.','This does not count tested numbers. Universal coverage comes from the engine certificate.'))
    return lines

def witness_values(w,d):
    # Avoid constructing absurdly large integers for presentation. Native proof
    # replay still validates the compressed certificate.
    xs=[1]*d;m=1
    for item in w['factors']:
        p=item['prime'];vs=item['valuations']
        if type(p) is not int or p<2 or len(vs)!=d+1 or any(type(v) is not int or v<0 for v in vs):raise ValueError('witness fields')
        if any(v*p.bit_length()>2048 for v in vs):return None
        for j,v in enumerate(vs[:-1]):xs[j]*=p**v
        m*=p**vs[-1]
        if max([m.bit_length(),*(x.bit_length() for x in xs)])>2048:return None
    if 'modulus' in w and m!=w['modulus']:raise ValueError('modulus mismatch')
    return m,xs

def run_claim(text,*,seconds=30):
    q=compile_claim(text);r=api.run('pipeline',q,seconds=seconds)
    v=api.verify(q,r,seconds=seconds)
    return {'schema':SCHEMA,'claim':text,'request':q,'report':r},v

def replay(session,*,seconds=30):
    try:
        if type(session) is not dict or set(session)!= {'schema','claim','request','report'} or session['schema']!=SCHEMA:return {'verified':False,'status':'INVALID_SESSION'}
        q=compile_claim(session['claim'])
        if wire.digest(q)!=wire.digest(session['request']) or session['report'].get('mode')!='pipeline':return {'verified':False,'status':'CLAIM_REQUEST_MISMATCH'}
        return api.verify(q,session['report'],seconds=seconds)
    except (ValueError,TypeError,KeyError,AttributeError,IndexError,RecursionError):return {'verified':False,'status':'INVALID_SESSION'}

def save(path,session):
    b=wire.bounded_encode(session,report=True)
    if len(b)>MAX_SESSION:raise ValueError('session size')
    wire.exclusive_write(path,b+b'\n')

def load(path):return wire.decode(wire.regular_bytes(path,MAX_SESSION+1),report=True)

def summarize(session,verdict,lang='es'):
    tr=lambda es,en:msg(lang,es,en)
    if verdict.get('verified') is not True:
        return tr('SIN RESULTADO VERIFICADO. Puede ser un límite de cálculo o un certificado incompatible. No prueba ni refuta la afirmación.','NO VERIFIED RESULT. The calculation may be incomplete or the certificate incompatible. It neither proves nor disproves the claim.')
    q=session['request'];r=session['report']['result'];a=q['request']['atoms'];f=q['queries'][0];d=q['request']['variables'];result=r['queries'][0]
    lines=[tr('Afirmación interpretada:','Interpreted claim:'),formula_text(f,a),'',tr('Dominio: m entero ≥ 2; x, y, z enteros (según las variables utilizadas).','Domain: integer m ≥ 2; integer x, y, z (as used).')]
    lines.append(tr('Motor: monomios exactos.','Engine: exact monomials.') if q['kind']=='divisibility' else tr('Motor: divisibilidad afín ponderada.','Engine: weighted affine divisibility.'))
    status=result['status'];w=result.get('witness')
    if status in ('MINIMUM_COUNTEREXAMPLE_MODULUS','REFUTED_UNIVERSAL_BOOLEAN_DIVISIBILITY','REFUTED_UNIVERSAL_WEIGHTED_DIVISIBILITY'):
        lines.extend(['',tr('REFUTADA — contraejemplo de módulo mínimo.','REFUTED — counterexample with smallest modulus.') if status!='REFUTED_UNIVERSAL_BOOLEAN_DIVISIBILITY' else tr('REFUTADA — contraejemplo; no se certificó el módulo mínimo.','REFUTED — counterexample; smallest modulus not certified.')])
        if q['kind']=='weighted':
            m=result['minimum_modulus'];vals=(m,w) if type(w) is list else None
            if vals is None:lines.append(tr('Se certificó una cantidad positiva de soluciones refutadoras, pero no se extrajo un testigo explícito. Módulo mínimo: ','A positive count of refuting solutions was certified, but no explicit witness was extracted. Smallest modulus: ')+str(m))
        else:vals=witness_values(w,d) if w else None
        if vals:
            m,xs=vals
            if m<2 or len(xs)!=d or evaluate(f,m,xs,a):raise ValueError('witness does not refute formula')
            lines.append(', '.join([f'm = {m}',*(f'{v} = {x}' for v,x in zip('xyz',xs))]))
            lines.append(tr('Comprobación directa de cada predicado:','Direct check of each predicate:'))
            for j,p in enumerate(a):
                n,div=atom_value(p,m,xs);lines.append(f'  {atom_text(p)}: '+(tr('verdadero','true') if n%div==0 else tr('falso','false'))+f' ({compact_int(n,lang)} mod {compact_int(div,lang)} = {compact_int(n%div,lang)})')
        elif q['kind']=='divisibility':lines.append(tr('El testigo está comprimido en el certificado.','The witness is compressed in the certificate.')+(f' m = {w["modulus"]}' if w and 'modulus' in w else ''))
    elif status in ('PROVED_UNIVERSAL_BOOLEAN_DIVISIBILITY','PROVED_UNIVERSAL_WEIGHTED_DIVISIBILITY'):
        vacuous=len(q['queries'])==2 and r['queries'][1]['status']==status
        lines.extend(['',tr('VERDADERA POR PREMISA IMPOSIBLE (vacua). No hay ningún caso que cumpla la premisa.','VACUOUSLY TRUE. No case satisfies the premise.') if vacuous else tr('DEMOSTRADA en el lenguaje de divisibilidad indicado, para todos los enteros del dominio.','PROVED in the stated divisibility language, for all integers in the domain.')])
    else:
        lines.extend(['',tr('Certificado reproducido, sin clasificación definitiva de esta consulta: ','Certificate replayed, without a definitive classification of this query: ')+str(status)])
    lines+=pattern_explanation(q,r,lang)
    counts=r['summary']['law_counts'];lines+=['',tr('Exploración de implicaciones del mismo banco:','Exploration of implications in the same bank:'),tr('Candidatas: ','Candidates: ')+str(r['summary']['candidate_count']),tr('No vacuas demostradas: ','Nonvacuous proved: ')+str(counts.get('PROVED_NONVACUOUS',0)),tr('Refutadas: ','Refuted: ')+str(counts.get('REFUTED',0)),tr('Premisas imposibles: ','Impossible premises: ')+str(counts.get('VACUOUS',0))]
    discovery=r.get('discovery') or {}
    laws=discovery.get('stored_minimal',[])[:3]
    if laws:
        lines+=['',tr('Otras implicaciones demostradas (premisas mínimas):','Other proved implications (minimal premises):')]
        def literal(pair):
            i,y=pair;return atom_text(a[i]) if y else 'not ('+atom_text(a[i])+')'
        for law in laws:
            lines.append('  '+(' and '.join(literal(p) for p in law['premise']) or tr('sin premisas','no premises'))+' => '+literal(law['target']))
    lines += ['',tr('Certificado reproducido localmente. No es una comprobación en Lean ni una solución de problemas arbitrarios.','Certificate replayed locally. Not a Lean kernel check or a solution to arbitrary problems.')]
    return '\n'.join(lines)

def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math guide',description='Offline bilingual guided divisibility explorer')
    g=p.add_mutually_exclusive_group();g.add_argument('--claim');g.add_argument('--preset',choices=[x[0] for x in PRESETS]);g.add_argument('--replay',type=Path)
    p.add_argument('--lang',choices=['es','en'],default='es');p.add_argument('--save',type=Path);p.add_argument('--seconds',type=float,default=30)
    a=p.parse_args(argv);lang=a.lang
    try:
        if a.save is not None and (a.save.exists() or a.save.is_symlink()):raise FileExistsError(a.save)
        if a.replay:
            if a.save:raise ValueError('replay does not accept save')
            s=load(a.replay);v=replay(s,seconds=a.seconds)
        else:
            claim=a.claim or next((x[1] for x in PRESETS if x[0]==a.preset),None)
            if a.claim is not None:claim=a.claim
            if claim is None:
                print(msg(lang,'Elegí un ejemplo o escribí una afirmación.','Choose an example or type a claim.'))
                for i,x in enumerate(PRESETS,1):print(f'{i}. {x[2 if lang=="es" else 3]} — {x[1]}')
                answer=input('> ').strip();claim=PRESETS[int(answer)-1][1] if answer in tuple(str(i) for i in range(1,len(PRESETS)+1)) else answer
            s,v=run_claim(claim,seconds=a.seconds)
        print(summarize(s,v,lang))
        if v.get('verified') is not True:return 3
        if a.save:save(a.save,s);print(msg(lang,'Certificado guardado.','Certificate saved.'))
        return 0
    except (ValueError,TypeError,KeyError,IndexError,OSError,OverflowError,RecursionError,EOFError,KeyboardInterrupt) as e:
        print(error_text(e,lang),file=sys.stderr);return 2
