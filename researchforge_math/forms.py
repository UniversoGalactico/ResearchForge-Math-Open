"""Bounded, non-executable entry forms for selected advanced mathematical modes.
The engine and its native verifier remain the authority on the submitted model.
"""
from __future__ import annotations
from dataclasses import dataclass
import math,re
from . import guide
from .cli import bundled_example

@dataclass(frozen=True)
class Field:
    key: str
    es: str
    en: str
    kind: str='int'
    lo: int=-64
    hi: int=64
    count: int=10

# Conservative UI limits; the existing CLI accepts the full supported ranges.
N=10**30
SCHEMAS={
 'prime':('prime',(Field('prime','Entero candidato a primo','Integer candidate for primality',lo=2,hi=N),)),
 'rooted-factor':('rooted-factor',(Field('a','Hojas de la primera rama (a)','Leaves of first branch (a)',lo=1,hi=N),Field('b','Hojas de la segunda rama (b)','Leaves of second branch (b)',lo=1,hi=N))),
 'rooted-hunt':('rooted-hunt',(Field('start','Primer módulo m = a+b+2','First modulus m = a+b+2',lo=4,hi=2048),Field('stop','Último módulo m','Last modulus m',lo=4,hi=2048))),
 'rooted-bank':('rooted-bank',(Field('moduli','Módulos fijos, separados por comas','Fixed moduli, comma-separated','vector',2,1000,8),)),
 'gtc-dataset':('gtc-dataset',(Field('max_a','Tamaño máximo de cada rama (1–100)','Maximum size of each branch (1–100)',lo=1,hi=100),Field('limit','Presupuesto sugerido de hipótesis posterior','Suggested subsequent hypothesis budget',lo=1,hi=10000))),
 'valuation':('valuation',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('premises','Premisas: exponentes de variables, luego potencia de m','Premises: variable exponents, then power of m','matrix',0,100,12),Field('goal','Conclusión: exponentes de variables, luego potencia de m','Goal: variable exponents, then power of m','vector',0,100,6))),
 'sharp':('sharp',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('premises','Premisas: exponentes de variables, luego potencia de m','Premises: variable exponents, then power of m','matrix',0,100,12),Field('product','Exponentes del producto cuya divisibilidad se busca','Exponents of product whose divisibility is sought','vector',0,100,5))),
 'divisibility':('divisibility-small',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('atoms','Predicados: exponentes de variables, luego potencia de m','Predicates: variable exponents, then power of m','matrix',0,100,6))),
 'linear':('linear-small',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('forms','Coeficientes de cada forma lineal','Coefficients of each linear form','matrix',-64,64,6))),
 'affine':('affine-small',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('forms','Coeficientes de cada forma, luego término constante','Coefficients of each form, then constant term','matrix',-64,64,6))),
 'weighted':('weighted-small',(Field('variables','Cantidad de variables (1–5)','Number of variables (1–5)',lo=1,hi=5),Field('atoms','Coeficientes, término constante, potencia de m','Coefficients, constant term, power of m','matrix',-64,64,6))),
 'threshold':('threshold',(Field('degree','Grado máximo del separador (1–10)','Maximum separator degree (1–10)',lo=1,hi=10),Field('rows','Observables enteros y etiqueta final (0/1)','Integer observables, then final label (0/1)','matrix',-1000000,1000000,100))),
 'alternation':('alternation',(Field('origin','Punto de origen','Origin point','vector',-1000000,1000000,5),Field('direction','Vector de dirección (no nulo)','Direction vector (nonzero)','vector',-1000000,1000000,5),Field('records','Parámetro entero t y etiqueta (0/1), t creciente','Integer parameter t and label (0/1), increasing t','matrix',-1000000,1000000,100))),
}

NOTES={
 'prime':('Busca un certificado de primalidad exacto, no solo una prueba probabilística. Un presupuesto agotado no clasifica el número.','Seeks an exact primality certificate, not just a probable-prime test. Budget exhaustion does not classify the number.'),
 'rooted-factor':('Clasificación T6 de raíz cero para dobles estrellas subdivididas. No resuelve la conjetura general de los árboles graciosos.','T6 root-zero classification for subdivided double stars. Does not solve the general Graceful Tree Conjecture.'),
 'rooted-hunt':('Busca colisiones de invariantes en el caso restringido de raíz cero. Un intervalo sin colisión no demuestra suficiencia.','Searches invariant collisions in the restricted root-zero setting. No collision in an interval does not prove sufficiency.'),
 'rooted-bank':('Busca una colisión contra un banco fijo de residuos, en el problema restringido de raíz cero.','Finds a collision against a fixed residue bank, in the restricted root-zero problem.'),
 'gtc-dataset':('Genera registros de dobles estrellas subdivididas con raíz cero. El presupuesto de hipótesis se conserva para otra etapa.','Generates restricted root-zero double-star records. The hypothesis budget is retained for a later stage.'),
 'valuation':('Cada fila a,b,k significa m^k divide x^a*y^b (para dos variables). Las premisas se combinan con Y.','Each row a,b,k means m^k divides x^a*y^b (for two variables). Premises are combined with AND.'),
 'sharp':('Como valoración, pero la meta contiene solo los exponentes del producto. Busca la potencia entera óptima de m garantizada.','As in valuation, but the goal contains only the product exponents. Finds the optimal guaranteed integer power of m.'),
 'divisibility':('Cada fila a,b,k significa m^k divide x^a*y^b. Clasifica patrones de verdad, no una única conjetura.','Each row a,b,k means m^k divides x^a*y^b. Classifies truth patterns, not a single conjecture.'),
 'linear':('Para dos variables, una fila 2,3 significa el predicado m divide 2*x+3*y.','For two variables, a row 2,3 denotes the predicate m divides 2*x+3*y.'),
 'affine':('Para dos variables, una fila 2,3,1 significa m divide 2*x+3*y+1.','For two variables, a row 2,3,1 means m divides 2*x+3*y+1.'),
 'weighted':('Para dos variables, una fila 2,3,1,2 significa m^2 divide 2*x+3*y+1.','For two variables, a row 2,3,1,2 means m^2 divides 2*x+3*y+1.'),
 'threshold':('Busca obstrucciones a separar las dos clases mediante el signo de un polinomio. Solo datos declarados.','Searches for obstructions to separating the two classes by polynomial sign. Declared records only.'),
 'alternation':('Cada registro (t,clase) corresponde al punto origen+t*dirección. Calcula una cota de grado por alternancias.','Each record (t,class) corresponds to origin+t*direction. Computes a degree lower bound from alternation.'),
}

class FormError(ValueError):
    def __init__(self,field,es,en):self.field=field;self.es=es;self.en=en;super().__init__(f'{field}: {en}')
    def text(self,lang):return self.field+': '+guide.msg(lang,self.es,self.en)

def err(k,es,en):raise FormError(k,es,en)

def integer(s,f):
    if not re.fullmatch(r'[+-]?[0-9]{1,31}',s.strip()):err(f.key,'se esperaba un entero','expected an integer')
    n=int(s)
    if not f.lo<=n<=f.hi:err(f.key,f'valor entre {f.lo} y {f.hi}',f'value between {f.lo} and {f.hi}')
    return n

def vector(s,f):
    items=s.split(',')
    if not 1<=len(items)<=32:err(f.key,'longitud inválida','invalid row length')
    return [integer(x,f) for x in items]

def values(f,s):
    if type(s) is not str or not 1<=len(s)<=16000:err(f.key,'campo vacío o demasiado largo','empty or too long')
    if f.kind=='int':return integer(s,f)
    if f.kind=='vector':
        a=vector(s,f)
        if len(a)>f.count:err(f.key,'demasiados valores','too many values')
        return a
    rows=[r for r in s.splitlines() if r.strip()]
    if not 1<=len(rows)<=f.count:err(f.key,f'usá 1 a {f.count} filas',f'use 1 to {f.count} rows')
    return [vector(r,f) for r in rows]

def defaults(mode):
    name,fs=SCHEMAS[mode];q=bundled_example(name)
    if mode=='weighted':q={**q,'atoms':[a['form']+[a['power']] for a in q['atoms']]}
    return {f.key: str(q[f.key]) if f.kind=='int' else ', '.join(map(str,q[f.key])) if f.kind=='vector' else '\n'.join(', '.join(map(str,r)) for r in q[f.key]) for f in fs}

def parse(mode,entries):
    if mode not in SCHEMAS:raise ValueError('form not available')
    _,fs=SCHEMAS[mode]
    if type(entries) is not dict or set(entries)!={f.key for f in fs}:raise ValueError('form fields')
    q={f.key:values(f,entries[f.key]) for f in fs}
    def rows(k,n,positive=False):
        if any(len(r)!=n for r in q[k]):err(k,f'cada fila debe tener {n} valores',f'each row must have {n} values')
        if positive and any(r[-1]<1 for r in q[k]):err(k,'la potencia de m debe ser positiva','the power of m must be positive')
    d=q.get('variables')
    if mode=='rooted-hunt' and (q['stop']<q['start'] or q['stop']-q['start']>100):err('stop','intervalo creciente de máximo 101 módulos','increasing interval of at most 101 moduli')
    if mode=='rooted-bank' and len(set(q['moduli']))!=len(q['moduli']):err('moduli','los módulos no deben repetirse','moduli must not repeat')
    if mode in ('valuation','sharp'):
        rows('premises',d+1,True);k='goal' if mode=='valuation' else 'product';n=d+1 if mode=='valuation' else d
        if len(q[k])!=n or (mode=='valuation' and q[k][-1]<1):err(k,f'se esperaban {n} valores y potencia positiva cuando corresponda',f'expected {n} values and positive power where applicable')
    if mode=='divisibility':rows('atoms',d+1,True)
    if mode in ('linear','affine'):rows('forms',d+(mode=='affine'))
    if mode=='weighted':
        rows('atoms',d+2,True)
        if any(r[-1]>8 for r in q['atoms']):err('atoms','potencias de m de 1 a 8','powers of m from 1 to 8')
        q['atoms']=[{'form':r[:-1],'power':r[-1]} for r in q['atoms']]
    if mode=='threshold':
        n=len(q['rows'][0]);rows('rows',n)
        if not 2<=n<=6 or math.comb(n-1+q['degree'],q['degree'])>125:err('rows','dimensión o grado demasiado grande','dimension or degree too large')
        if {r[-1] for r in q['rows']}!={0,1}:err('rows','se requieren etiquetas 0 y 1, ambas presentes','labels 0 and 1 must both be present')
    if mode=='alternation':
        if len(q['direction'])!=len(q['origin']) or not any(q['direction']):err('direction','dimensión igual al origen, dirección no nula','same dimension as origin, nonzero direction')
        rows('records',2)
        if any(r[1] not in (0,1) for r in q['records']) or any(a[0]>=b[0] for a,b in zip(q['records'],q['records'][1:])):err('records','t estrictamente creciente, etiqueta 0/1','strictly increasing t, label 0/1')
    return q

class Editor:
    def __init__(self,parent,mode,lang,apply):
        import tkinter as tk
        from tkinter import ttk
        self.lang=lang;self.mode=mode;self.apply=apply;self.window=tk.Toplevel(parent);self.window.title('ResearchForge — '+mode);self.window.transient(parent);self.window.geometry('640x560');self.window.minsize(500,430)
        self.window.columnconfigure(0,weight=1);self.window.rowconfigure(0,weight=1)
        outer=ttk.Frame(self.window,padding=12);outer.grid(sticky='nsew');outer.columnconfigure(0,weight=1);outer.rowconfigure(1,weight=1)
        ttk.Label(outer,text=self.tr('Configurar problema','Configure problem')+' — '+mode,font=('TkDefaultFont',14,'bold')).grid(row=0,column=0,sticky='w',pady=4)
        pane=ttk.Frame(outer);pane.grid(row=1,column=0,sticky='nsew');pane.columnconfigure(0,weight=1);pane.rowconfigure(0,weight=1)
        canvas=tk.Canvas(pane,highlightthickness=0,background='#f4f6f9');canvas.grid(row=0,column=0,sticky='nsew');scroll=ttk.Scrollbar(pane,command=canvas.yview);scroll.grid(row=0,column=1,sticky='ns');canvas.configure(yscrollcommand=scroll.set)
        f=ttk.Frame(canvas);item=canvas.create_window(0,0,window=f,anchor='nw');f.columnconfigure(0,weight=1);f.bind('<Configure>',lambda e:canvas.configure(scrollregion=canvas.bbox('all')));canvas.bind('<Configure>',lambda e:canvas.itemconfigure(item,width=e.width))
        ttk.Label(f,text=self.tr(*NOTES[mode]),wraplength=450).grid(row=0,column=0,sticky='ew',pady=5)
        ttk.Label(f,text=self.tr('Separá números con comas; una fila por línea. No se ejecuta código.','Separate numbers by commas; one row per line. No code is executed.'),wraplength=450).grid(row=1,column=0,sticky='ew',pady=5)
        self.fields={};ds=defaults(mode)
        for i,field in enumerate(SCHEMAS[mode][1]):
            ttk.Label(f,text=self.tr(field.es,field.en),wraplength=450).grid(row=2*i+2,column=0,sticky='w',pady=(6,2))
            if field.kind=='matrix':w=tk.Text(f,height=5,wrap='none',font='TkFixedFont');w.insert('1.0',ds[field.key]);w.bind('<Tab>',lambda e:(e.widget.tk_focusNext().focus_set(),'break')[1]);w.bind('<Shift-Tab>',lambda e:(e.widget.tk_focusPrev().focus_set(),'break')[1])
            else:w=ttk.Entry(f);w.insert(0,ds[field.key])
            w.grid(row=2*i+3,column=0,sticky='ew');self.fields[field.key]=(field,w)
        self.status=ttk.Label(outer,wraplength=480);self.status.grid(row=2,column=0,sticky='ew',pady=5)
        bar=ttk.Frame(outer);bar.grid(row=3,column=0,sticky='ew');ttk.Button(bar,text=self.tr('Analizar y verificar','Analyze and verify'),command=self.submit,style='Primary.TButton').pack(side='left');ttk.Button(bar,text=self.tr('Cancelar','Cancel'),command=self.close).pack(side='left',padx=5)
        self.window.protocol('WM_DELETE_WINDOW',self.close);self.window.bind('<Escape>',lambda _:self.close());self.window.grab_set();next(iter(self.fields.values()))[1].focus_set()
    def tr(self,es,en):return guide.msg(self.lang,es,en)
    def submit(self):
        try:q=parse(self.mode,{k:w.get('1.0','end-1c') if f.kind=='matrix' else w.get() for k,(f,w) in self.fields.items()})
        except FormError as e:self.status.configure(text=e.text(self.lang));return
        self.apply(q);self.close()
    def close(self):self.window.grab_release();self.window.destroy()
