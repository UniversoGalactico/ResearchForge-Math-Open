"""Optional graphical finite-record CSV workspace, never a universal proof."""
from __future__ import annotations
import queue, threading
from pathlib import Path
from . import tableguide,guide,wire

class TableStudio:
    def __init__(self,parent,lang):
        import tkinter as tk
        from tkinter import ttk
        self.window=tk.Toplevel(parent);self.window.title('ResearchForge — CSV');self.window.geometry('760x600');self.window.minsize(560,410);self.window.columnconfigure(0,weight=1);self.window.rowconfigure(0,weight=1)
        self.lang=lang;self.session=None;self.verdict=None;self.data=tableguide.demo_data();self.challenge=tableguide.demo_challenge();self.busy=False;self.closed=False;self.jobs=queue.Queue()
        frame=ttk.Frame(self.window,padding=12);frame.grid(sticky='nsew');frame.columnconfigure(0,weight=1);frame.rowconfigure(4,weight=1)
        ttk.Label(frame,text=self.tr('Explorar datos (CSV)','Explore data (CSV)'),font=('TkDefaultFont',16,'bold')).grid(row=0,column=0,sticky='w')
        ttk.Label(frame,text=self.tr('Solo registros finitos. Ningún resultado constituye una demostración universal.','Finite records only. No result constitutes a universal proof.'),wraplength=530).grid(row=1,column=0,sticky='w',pady=5)
        opts=ttk.Frame(frame);opts.grid(row=2,column=0,sticky='ew');opts.columnconfigure(2,weight=1)
        self.label=ttk.Label(opts,text=self.tr('Ejemplo: producto divisible por 6','Example: product divisible by 6'),wraplength=500);self.label.grid(row=0,column=0,columnspan=5,sticky='ew',pady=4)
        ttk.Label(opts,text=self.tr('Objetivo','Target')).grid(row=1,column=0,sticky='w');self.target=tk.StringVar(value='target');self.target_entry=ttk.Entry(opts,textvariable=self.target,width=12);self.target_entry.grid(row=1,column=1,sticky='w',padx=5)
        ttk.Label(opts,text=self.tr('Separador','Delimiter')).grid(row=1,column=2,sticky='e');self.delim=tk.StringVar(value=',');self.sep=ttk.Combobox(opts,textvariable=self.delim,values=(',', ';','tab'),state='readonly',width=5);self.sep.grid(row=1,column=3,padx=5)
        ttk.Label(opts,text=self.tr('Candidatas','Candidates')).grid(row=2,column=0,sticky='w');self.limit=tk.StringVar(value='1000');self.limit_entry=ttk.Combobox(opts,textvariable=self.limit,values=('100','1000','5000','10000'),state='readonly',width=12);self.limit_entry.grid(row=2,column=1,sticky='w',padx=5,pady=3)
        ttk.Label(opts,text=self.tr('Análisis','Analysis')).grid(row=2,column=2,sticky='e');self.analysis=tk.StringVar(value='campaign');self.analysis_entry=ttk.Combobox(opts,textvariable=self.analysis,values=('campaign','observe','audit'),state='readonly',width=10);self.analysis_entry.grid(row=2,column=3,padx=5)
        bar=ttk.Frame(frame);bar.grid(row=3,column=0,sticky='ew',pady=7)
        self.buttons=[]
        for es,en,fn in [('Cargar','Load',self.load_csv),('Ejemplo','Example',self.example),('Explorar','Explore',self.start),('Guardar','Save',self.save),('Abrir','Open',self.open_cert)]:
            b=ttk.Button(bar,text=self.tr(es,en),command=fn,width=0);i=len(self.buttons);bar.columnconfigure(i,weight=1,uniform='action');b.grid(row=0,column=i,sticky='ew',padx=2);self.buttons.append(b)
        self.template_button=ttk.Button(frame,text=self.tr('Plantilla CSV','CSV template'),command=self.export_csv);bottom=ttk.Frame(frame);bottom.grid(row=6,column=0,sticky='ew');self.template_button.destroy();self.template_button=ttk.Button(bottom,text=self.tr('Plantilla CSV','CSV template'),command=self.export_csv);self.template_button.pack(side='left');self.challenge_button=ttk.Button(bottom,text=self.tr('Cargar contraste','Load challenge'),command=self.load_challenge);self.challenge_button.pack(side='left',padx=5);self.challenge_label=ttk.Label(bottom,text=self.tr('Contraste de ejemplo','Example challenge'));self.challenge_label.pack(side='left')
        pane=ttk.Frame(frame);pane.grid(row=4,column=0,sticky='nsew');pane.rowconfigure(0,weight=1);pane.columnconfigure(0,weight=1)
        self.result=tk.Text(pane,wrap='word',state='disabled');self.result.grid(row=0,column=0,sticky='nsew');scroll=ttk.Scrollbar(pane,command=self.result.yview);scroll.grid(row=0,column=1,sticky='ns');self.result.configure(yscrollcommand=scroll.set)
        self.status=ttk.Label(frame,text=self.tr('Listo.','Ready.'),wraplength=530);self.status.grid(row=5,column=0,sticky='ew',pady=5)
        for v in (self.target,self.delim,self.limit,self.analysis):v.trace_add('write',self.changed)
        self.set_result(self.tr('Explorá el ejemplo o elegí un CSV UTF-8 con columnas de enteros y un objetivo 0/1.','Explore the example or choose a UTF-8 CSV with integer columns and a 0/1 target.'));self.refresh();self.window.protocol('WM_DELETE_WINDOW',self.close);self.poll_id=self.window.after(60,self.poll)
    def tr(self,es,en):return guide.msg(self.lang,es,en)
    def changed(self,*args):
        if not self.busy:self.session=None;self.verdict=None;self.refresh();self.set_result(self.tr('Configuración modificada. Ejecutá Explorar.','Settings changed. Run Explore.'))
    def set_result(self,s):self.result.configure(state='normal');self.result.delete('1.0','end');self.result.insert('1.0',s);self.result.configure(state='disabled')
    def refresh(self):
        valid=self.verdict is not None and self.verdict.get('verified') is True
        for i,b in enumerate(self.buttons):b.configure(state='disabled' if self.busy or (i==3 and not valid) else 'normal')
        self.target_entry.configure(state='disabled' if self.busy else 'normal');self.sep.configure(state='disabled' if self.busy else 'readonly');self.limit_entry.configure(state='disabled' if self.busy or self.analysis.get()=='observe' else 'readonly');self.analysis_entry.configure(state='disabled' if self.busy else 'readonly');self.template_button.configure(state='disabled' if self.busy else 'normal');self.challenge_button.configure(state='normal' if not self.busy and self.analysis.get()=='audit' else 'disabled')
    def load_csv(self):
        from tkinter import filedialog
        if self.busy:return
        p=filedialog.askopenfilename(parent=self.window,filetypes=[('CSV','*.csv'),('All files','*')]);
        if not p:return
        try:data=wire.regular_bytes(Path(p),tableguide.MAX_CSV)
        except (OSError,ValueError) as e:self.set_result(guide.error_text(e,self.lang));return
        self.data=data;self.challenge=None;self.challenge_label.configure(text=self.tr("Sin contraste","No challenge"));self.changed();self.label.configure(text=self.tr('CSV seleccionado: ','Selected CSV: ')+Path(p).name)
    def load_challenge(self):
        from tkinter import filedialog
        if self.busy:return
        p=filedialog.askopenfilename(parent=self.window,filetypes=[('CSV','*.csv'),('All files','*')]);
        if not p:return
        try:self.challenge=wire.regular_bytes(Path(p),tableguide.MAX_CSV)
        except (OSError,ValueError) as e:self.set_result(guide.error_text(e,self.lang));return
        self.challenge_label.configure(text=self.tr('Contraste cargado','Challenge loaded'));self.changed()
    def example(self):
        if self.busy:return
        self.data=tableguide.demo_data();self.challenge=tableguide.demo_challenge();self.challenge_label.configure(text=self.tr('Contraste de ejemplo','Example challenge'));self.target.set('target');self.delim.set(',');self.limit.set('1000');self.analysis.set('campaign');self.label.configure(text=self.tr('Ejemplo: producto divisible por 6','Example: product divisible by 6'));self.changed()
    def task(self,fn):
        if self.busy:return
        self.session=None;self.verdict=None;self.busy=True;self.refresh();self.set_result(self.tr('Calculando y verificando…','Computing and verifying…'))
        jobs=self.jobs
        def work():
            try:jobs.put(('ok',fn()))
            except Exception as e:jobs.put(('error',e))
        threading.Thread(target=work,daemon=True).start()
    def start(self):
        if self.busy:return
        d,t,l,sep,mode=self.data,self.target.get(),int(self.limit.get()),self.delim.get(),self.analysis.get();sep='\t' if sep=='tab' else sep
        if mode=='audit':
            c=self.challenge
            if c is None:self.set_result(self.tr('Cargá un CSV de contraste disjunto.','Load a disjoint challenge CSV.'));return
            self.task(lambda:tableguide.run_audit(d,c,t,l,sep))
        else:self.task(lambda:tableguide.run_table(d,t,l,sep,analysis=mode))
    def export_csv(self):
        from tkinter import filedialog
        p=filedialog.asksaveasfilename(parent=self.window,defaultextension='.csv',initialfile='example.csv',confirmoverwrite=False,filetypes=[('CSV','*.csv')])
        if p:
            try:wire.exclusive_write(Path(p),tableguide.demo_data());self.status.configure(text=self.tr('CSV guardado.','CSV saved.'))
            except (ValueError,OSError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def save(self):
        from tkinter import filedialog
        if self.busy or self.verdict is None or self.verdict.get('verified') is not True:return
        p=filedialog.asksaveasfilename(parent=self.window,defaultextension='.json',initialfile='researchforge-table.json',confirmoverwrite=False,filetypes=[('JSON','*.json')]);
        if p:
            try:tableguide.save(Path(p),self.session);self.status.configure(text=self.tr('Guardado.','Saved.'))
            except (OSError,ValueError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def open_cert(self):
        from tkinter import filedialog
        if self.busy:return
        p=filedialog.askopenfilename(parent=self.window,filetypes=[('JSON','*.json')]);
        if p:
            def work():s=tableguide.load(Path(p));return s,tableguide.replay(s)
            self.task(work)
    def poll(self):
        if self.closed:return
        try:k,v=self.jobs.get_nowait()
        except queue.Empty:pass
        else:
            self.busy=False
            if k=='ok':
                s,verdict=v
                try:
                    self.set_result(tableguide.summarize(s,verdict,self.lang))
                    if verdict.get('verified') is True:
                        # Restore the actual saved dataset and settings, not a stale example.
                        import csv,io
                        q=s['request'];mode=s['report']['mode'];
                        if mode=='audit':self.challenge=tableguide.csv_bytes(q['challenge']);q=q['training'];self.challenge_label.configure(text=self.tr('Contraste verificado','Verified challenge'))
                        else:self.challenge=None;self.challenge_label.configure(text=self.tr('Sin contraste','No challenge'))
                        self.data=tableguide.csv_bytes(q);self.target.set(q['target']);self.delim.set(',');self.limit.set(str(q.get('limit',1000)));self.analysis.set(s['report']['mode']);self.label.configure(text=self.tr('Registros verificados de la sesión','Verified session records'));self.session=s;self.verdict=verdict;self.set_result(tableguide.summarize(s,verdict,self.lang))
                except (ValueError,TypeError,KeyError,IndexError) as e:self.set_result(guide.error_text(e,self.lang))
            else:self.set_result(self.tr(v.es,v.en) if isinstance(v,tableguide.TableError) else guide.error_text(v,self.lang))
            self.refresh()
        self.poll_id=self.window.after(60,self.poll)
    def close(self):
        if self.busy:
            from tkinter import messagebox
            messagebox.showinfo('ResearchForge',self.tr('Esperá a que termine el cálculo.','Wait for the calculation to finish.'),parent=self.window);return
        self.closed=True;self.window.after_cancel(self.poll_id);self.window.destroy()
