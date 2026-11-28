"""Structured implication builder for users who do not know the textual DSL."""
from __future__ import annotations
from . import guide

TERMS=('x','y','z','x*y','x^2','y^2','z^2','x*y^2','x+y','x-y','x-1','y-1','2*x','2*y','x+y+1','1','0')
MODULI=('m','m^2','m^3')

def compose(premises,conclusions,premise_op='and',conclusion_op='or'):
    """Return a complete explicit statement, using only listed controls."""
    if premise_op not in ('and','or') or conclusion_op not in ('and','or'):raise ValueError('builder operator')
    def clause(row):
        if type(row) not in (tuple,list) or len(row)!=3:raise ValueError('builder predicate')
        m,rel,term=row
        if m not in MODULI or rel not in ('|','!|') or term not in TERMS:raise ValueError('builder predicate')
        return f'{m} {rel} {term}'
    def part(rows,op):
        if not 1<=len(rows)<=2:raise ValueError('builder row count')
        v=[clause(r) for r in rows];return v[0] if len(v)==1 else '('+(' '+op+' ').join(v)+')'
    claim=part(premises,premise_op)+' => '+part(conclusions,conclusion_op)
    guide.compile_claim(claim)
    return claim

class Builder:
    def __init__(self,parent,lang,apply):
        import tkinter as tk
        from tkinter import ttk
        self.lang=lang;self.apply=apply;self.window=tk.Toplevel(parent);self.window.title(self.tr('Construir afirmación','Build claim'));self.window.transient(parent);self.window.resizable(True,False);self.window.columnconfigure(0,weight=1)
        f=ttk.Frame(self.window,padding=16);f.grid(sticky='nsew');f.columnconfigure(3,weight=1)
        ttk.Label(f,text=self.tr('Construí una implicación','Build an implication'),font=('TkDefaultFont',15,'bold')).grid(row=0,column=0,columnspan=5,sticky='w',pady=(0,8))
        ttk.Label(f,text=self.tr('Elegí qué debe cumplirse y qué debería ocurrir entonces.','Choose what must hold and what should follow.'),wraplength=510).grid(row=1,column=0,columnspan=5,sticky='w',pady=(0,10))
        self.relations=(self.tr('divide','divides'),self.tr('no divide','does not divide'));self.connectors=(self.tr('Y','AND'),self.tr('O','OR'));self.rows=[];self.enabled=[];self.connect=[]
        def build_row(row,number,initial,optional=False):
            flag=tk.BooleanVar(value=not optional);self.enabled.append(flag)
            if optional:ttk.Checkbutton(f,text=self.tr('Agregar','Add'),variable=flag,command=self.refresh).grid(row=row,column=0,sticky='w')
            else:ttk.Label(f,text=str(number)).grid(row=row,column=0,sticky='w')
            vars=[tk.StringVar(value=v) for v in initial];widgets=[]
            for j,(v,values,w) in enumerate(zip(vars,(MODULI,self.relations,TERMS),(7,16,17)),1):
                box=ttk.Combobox(f,textvariable=v,values=values,width=w,state='readonly');box.grid(row=row,column=j,sticky='ew',padx=3,pady=3);widgets.append(box)
            self.rows.append((vars,widgets))
        ttk.Label(f,text=self.tr('SI (premisa)','IF (premise)'),font=('TkDefaultFont',11,'bold')).grid(row=2,column=0,columnspan=5,sticky='w')
        build_row(3,1,('m',self.relations[0],'x*y'));v=tk.StringVar(value=self.connectors[0]);self.connect.append(v);self.pconn=ttk.Combobox(f,textvariable=v,values=self.connectors,state='readonly',width=7);self.pconn.grid(row=4,column=1,sticky='w',padx=3);build_row(5,2,('m',self.relations[0],'y'),True)
        ttk.Label(f,text=self.tr('ENTONCES (conclusión)','THEN (conclusion)'),font=('TkDefaultFont',11,'bold')).grid(row=6,column=0,columnspan=5,sticky='w',pady=(12,0))
        build_row(7,1,('m',self.relations[0],'x'));v=tk.StringVar(value=self.connectors[1]);self.connect.append(v);self.cconn=ttk.Combobox(f,textvariable=v,values=self.connectors,state='readonly',width=7);self.cconn.grid(row=8,column=1,sticky='w',padx=3);build_row(9,2,('m',self.relations[0],'y'),True);self.enabled[3].set(True)
        self.status=ttk.Label(f,wraplength=510);self.status.grid(row=10,column=0,columnspan=5,sticky='ew',pady=8)
        ttk.Button(f,text=self.tr('Usar afirmación','Use claim'),command=self.submit,style='Primary.TButton').grid(row=11,column=0,columnspan=3,sticky='w');ttk.Button(f,text=self.tr('Cancelar','Cancel'),command=self.close).grid(row=11,column=3,sticky='e')
        self.window.protocol('WM_DELETE_WINDOW',self.close);self.window.bind('<Escape>',lambda _:self.close());self.refresh();self.window.grab_set();self.rows[0][1][0].focus_set()
    def tr(self,es,en):return guide.msg(self.lang,es,en)
    def refresh(self):
        for i,(_,widgets) in enumerate(self.rows):
            for w in widgets:w.configure(state='readonly' if self.enabled[i].get() else 'disabled')
        self.pconn.configure(state='readonly' if self.enabled[1].get() else 'disabled');self.cconn.configure(state='readonly' if self.enabled[3].get() else 'disabled')
    def submit(self):
        try:
            rows=[]
            for i,(vs,_) in enumerate(self.rows):
                m,rel,t=[v.get() for v in vs];rows.append((m,'|' if rel==self.relations[0] else '!|',t))
            ps=[rows[i] for i in (0,1) if self.enabled[i].get()];cs=[rows[i] for i in (2,3) if self.enabled[i].get()];op=['and' if v.get()==self.connectors[0] else 'or' for v in self.connect]
            s=compose(ps,cs,*op);self.apply(s);self.close()
        except (ValueError,TypeError,IndexError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def close(self):
        self.window.grab_release();self.window.destroy()
