"""Graphical browser for all forty original workflows and local JSON inputs."""
from __future__ import annotations
import json,queue,threading
from pathlib import Path
from . import lab,guide,wire,forms
from .registry import MODES,BANK_KINDS

class LabStudio:
    def __init__(self,parent,lang):
        import tkinter as tk
        from tkinter import ttk
        self.window=tk.Toplevel(parent);self.window.title('ResearchForge — Lab');self.window.geometry('880x650');self.window.minsize(600,480);self.window.rowconfigure(0,weight=1);self.window.columnconfigure(0,weight=1)
        self.lang=lang;self.modes=sorted(MODES);self.session=None;self.verdict=None;self.busy=False;self.closed=False;self.jobs=queue.Queue()
        f=ttk.Frame(self.window,padding=14);f.grid(sticky='nsew');f.columnconfigure(0,weight=1);f.rowconfigure(6,weight=1)
        ttk.Label(f,text=self.tr('Laboratorio avanzado','Advanced laboratory'),font=('TkDefaultFont',16,'bold')).grid(row=0,column=0,sticky='w')
        ttk.Label(f,text=self.tr('40 operaciones originales. Los ejemplos preparan automáticamente sus requisitos; las entradas propias usan JSON explícito.','40 original operations. Examples prepare prerequisites automatically; custom inputs use explicit JSON.'),wraplength=560).grid(row=1,column=0,sticky='w',pady=5)
        self.selected=ttk.Combobox(f,state='readonly',values=[f'{m} — '+(lab.SPANISH[m] if lang=='es' else MODES[m].description) for m in self.modes]);self.selected.grid(row=2,column=0,sticky='ew');self.selected.current(self.modes.index('pipeline'));self.selected.bind('<<ComboboxSelected>>',self.changed)
        self.scope=ttk.Label(f,wraplength=560);self.scope.grid(row=3,column=0,sticky='ew',pady=5)
        toolbar=ttk.Frame(f);toolbar.grid(row=4,column=0,sticky='ew',pady=5);self.buttons=[]
        for es,en,fn in [('Ejemplo','Example',self.start_example),('Solicitud JSON','JSON request',self.custom),('Guardar','Save',self.save),('Abrir','Open',self.open_session)]:
            b=ttk.Button(toolbar,text=self.tr(es,en),command=fn,width=0);i=len(self.buttons);toolbar.columnconfigure(i,weight=1,uniform='action');b.grid(row=0,column=i,sticky='ew',padx=2);self.buttons.append(b)
        self.status=ttk.Label(f,wraplength=560,style='Status.TLabel');self.status.grid(row=5,column=0,sticky='ew')
        pane=ttk.Frame(f);pane.grid(row=6,column=0,sticky='nsew',pady=4);pane.rowconfigure(0,weight=1);pane.columnconfigure(0,weight=1)
        self.result=tk.Text(pane,wrap='word',font='TkTextFont',state='disabled');self.result.grid(row=0,column=0,sticky='nsew');scroll=ttk.Scrollbar(pane,command=self.result.yview);scroll.grid(row=0,column=1,sticky='ns');self.result.configure(yscrollcommand=scroll.set)
        bottom=ttk.Frame(f);bottom.grid(row=7,column=0,sticky='ew',pady=(5,0));self.inspect_button=ttk.Button(bottom,text=self.tr('Ver sesión','View session'),command=self.inspect);self.inspect_button.pack(side='left');self.request_button=ttk.Button(bottom,text=self.tr('Solicitud','Request'),command=self.export_request);self.request_button.pack(side='left',padx=5);self.form_button=ttk.Button(bottom,text=self.tr('Configurar','Configure'),command=self.configure_problem);self.form_button.pack(side='left',padx=5);self.csv_button=ttk.Button(bottom,text=self.tr('Datos CSV','CSV data'),command=self.export_csv);self.csv_button.pack(side='left',padx=5)
        self.window.protocol('WM_DELETE_WINDOW',self.close);self.changed();self.poll_id=self.window.after(70,self.poll)
    def tr(self,es,en):return guide.msg(self.lang,es,en)
    def mode(self):return self.modes[self.selected.current()]
    def changed(self,event=None):
        if self.busy:return
        self.session=None;self.verdict=None;m=self.mode();spec=MODES[m]
        scope=self.tr('Motor ','Engine ')+spec.engine+' · '+spec.scope
        if spec.bank=='required':scope+=self.tr(' · Requiere banco certificado',' · Requires certified bank')
        self.scope.configure(text=scope);self.status.configure(text=self.tr('Listo.','Ready.'));self.set_result(self.tr('Ejecutá el ejemplo para explorar esta operación con datos pequeños. Podés guardar el certificado completo.','Run the example to explore this operation on small inputs. You can save the full certificate.'));self.refresh()
    def set_result(self,s):self.result.configure(state='normal');self.result.delete('1.0','end');self.result.insert('1.0',s);self.result.configure(state='disabled')
    def refresh(self):
        valid=self.verdict is not None and self.verdict.get('verified') is True
        self.selected.configure(state='disabled' if self.busy else 'readonly')
        for i,b in enumerate(self.buttons):b.configure(state='disabled' if self.busy or (i==2 and not valid) else 'normal')
        for b in (self.inspect_button,self.request_button):b.configure(state='normal' if valid and not self.busy else 'disabled')
        self.form_button.configure(state='normal' if not self.busy and self.mode() in forms.SCHEMAS else 'disabled');self.csv_button.configure(state='normal' if valid and not self.busy and self.mode() in lab.EXPORT_RECORDS else 'disabled')
    def task(self,fn):
        if self.busy:return
        self.session=None;self.verdict=None;self.busy=True;self.refresh();self.set_result(self.tr('Calculando localmente. Cada etapa tiene un presupuesto de 40 segundos.','Running locally. Each stage has a 40-second budget.'));jobs=self.jobs
        def progress(stage,mode):jobs.put(('progress',(stage,mode)))
        def work():
            try:jobs.put(('ok',fn(progress)))
            except Exception as e:jobs.put(('error',e))
        threading.Thread(target=work,daemon=True).start()
    def start_example(self):
        if self.busy:return
        m=self.mode();self.task(lambda notify:lab.run_recipe(m,progress=notify))
    def configure_problem(self):
        if self.busy or self.mode() not in forms.SCHEMAS:return
        m=self.mode()
        self.editor=forms.Editor(self.window,m,self.lang,lambda q:self.task(lambda notify:lab.run_request(m,q,progress=notify)))
    def custom(self):
        if self.busy:return
        from tkinter import filedialog,simpledialog
        m=self.mode();p=filedialog.askopenfilename(parent=self.window,title=self.tr('Elegí solicitud JSON','Choose JSON request'),filetypes=[('JSON','*.json')]);
        if not p:return
        bank=None;kind='divisibility'
        if MODES[m].bank=='required':
            kind=simpledialog.askstring('ResearchForge',self.tr('Tipo de banco: ','Bank kind: ')+', '.join(BANK_KINDS),initialvalue='divisibility',parent=self.window)
            if kind is None:return
            if kind not in BANK_KINDS:self.set_result(self.tr('Tipo de banco no válido.','Invalid bank kind.'));return
            bank=filedialog.askopenfilename(parent=self.window,title=self.tr('Elegí banco certificado JSON','Choose certified bank JSON'),filetypes=[('JSON','*.json')]);
            if not bank:return
        # For large data, complex budgets and composition, the existing CLI is still available.
        def work(notify):
            q=wire.decode(wire.regular_bytes(Path(p),4*1024*1024));b=lab.load_bank(Path(bank),kind) if bank else None
            return lab.run_request(m,q,bank=b,kind=kind,progress=notify)
        self.task(work)
    def save(self):
        if self.busy or self.verdict is None or self.verdict.get('verified') is not True:return
        from tkinter import filedialog
        p=filedialog.asksaveasfilename(parent=self.window,defaultextension='.json',initialfile='researchforge-lab.json',confirmoverwrite=False,filetypes=[('JSON','*.json')])
        if p:
            try:lab.save(Path(p),self.session);self.status.configure(text=self.tr('Sesión guardada.','Session saved.'))
            except (OSError,ValueError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def open_session(self):
        if self.busy:return
        from tkinter import filedialog
        p=filedialog.askopenfilename(parent=self.window,filetypes=[('JSON','*.json')]);
        if p:
            def work(notify):s=lab.load(Path(p));notify('verify',s.get('report',{}).get('mode','session'));return s,lab.replay(s)
            self.task(work)
    def inspect(self):
        if self.session is None or self.busy:return
        import tkinter as tk
        from tkinter import ttk
        top=tk.Toplevel(self.window);top.title(self.tr('Vista de la sesión','Session preview'));top.geometry('760x520');top.rowconfigure(0,weight=1);top.columnconfigure(0,weight=1)
        text=tk.Text(top,wrap='word',font='TkFixedFont');text.grid(row=0,column=0,sticky='nsew');scroll=ttk.Scrollbar(top,command=text.yview);scroll.grid(row=0,column=1,sticky='ns');text.configure(yscrollcommand=scroll.set)
        cap=64000;n=0;parts=[]
        for chunk in json.JSONEncoder(ensure_ascii=False,indent=2).iterencode(self.session):
            remaining=cap-n;parts.append(chunk[:remaining]);n+=min(len(chunk),remaining)
            if n>=cap:parts.append('\n\n'+self.tr('[Vista truncada; guardá la sesión completa.]','[Preview truncated; save the full session.]'));break
        text.insert('end',''.join(parts))
        text.configure(state='disabled')
    def export_csv(self):
        if self.session is None or self.busy:return
        from tkinter import filedialog,messagebox
        part='training'
        if self.mode()=='audit' and messagebox.askyesno('ResearchForge',self.tr('¿Exportar el CSV de contraste? No = entrenamiento.','Export challenge CSV? No = training.'),parent=self.window):part='challenge'
        p=filedialog.asksaveasfilename(parent=self.window,defaultextension='.csv',initialfile='researchforge-records.csv',confirmoverwrite=False,filetypes=[('CSV','*.csv')])
        if p:
            # Replay can take time; use the normal worker queue, and retain the session.
            s=self.session;v=self.verdict;lang=self.lang
            def work(notify):
                notify('verify',s['report']['mode']);info=lab.export_records(s,Path(p),part)
                return s,v,guide.msg(lang,'CSV guardado: ','CSV saved: ')+str(info['records'])
            self.task(work)
    def export_request(self):
        if self.session is None or self.busy:return
        from tkinter import filedialog
        p=filedialog.asksaveasfilename(parent=self.window,defaultextension='.json',initialfile='request.json',confirmoverwrite=False,filetypes=[('JSON','*.json')]);
        if p:
            try:wire.exclusive_write(Path(p),wire.bounded_encode(self.session['request'])+b'\n');self.status.configure(text=self.tr('Solicitud guardada. El banco, si corresponde, está en la sesión.','Request saved. The bank, if applicable, is in the session.'))
            except (OSError,ValueError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def poll(self):
        if self.closed:return
        try:
            while True:
                k,v=self.jobs.get_nowait()
                if k=='progress':
                    stage,mode=v;word={'prepare':self.tr('Preparando','Preparing'),'run':self.tr('Calculando','Computing'),'verify':self.tr('Verificando','Verifying')}[stage];self.status.configure(text=word+': '+str(mode));continue
                self.busy=False;note=None
                if k=='ok':
                    s,verdict,*notes=v;note=notes[0] if notes else None
                    try:
                        result=lab.summary(s,verdict,self.lang)
                        if verdict.get('verified') is True:
                            self.session=s;self.verdict=verdict;self.selected.current(self.modes.index(s['report']['mode']));self.scope.configure(text=s['report']['scope'])
                        self.set_result(result)
                    except (ValueError,TypeError,KeyError,IndexError) as e:self.set_result(guide.error_text(e,self.lang))
                elif isinstance(v,lab.PrerequisiteError):self.set_result(self.tr('Paso previo incompleto: ','Incomplete prerequisite: ')+str(v))
                else:self.set_result(guide.error_text(v,self.lang))
                self.status.configure(text=note or self.tr('Listo.','Ready.'));self.refresh()
        except queue.Empty:pass
        self.poll_id=self.window.after(70,self.poll)
    def close(self):
        if self.busy:
            from tkinter import messagebox
            messagebox.showinfo('ResearchForge',self.tr('Hay un cálculo en curso.','A calculation is running.'),parent=self.window);return
        self.closed=True;self.window.after_cancel(self.poll_id);self.window.destroy()
