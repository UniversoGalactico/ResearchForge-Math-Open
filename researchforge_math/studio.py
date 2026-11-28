"""Optional Tk desktop guide. All computation uses the verified local API.
No server, web browser, network, or user code execution is required.
"""
from __future__ import annotations
import argparse, queue, threading, sys
from pathlib import Path
from . import guide

class Studio:
    def __init__(self,root,lang='es'):
        import tkinter as tk
        from tkinter import ttk
        self.tk=tk;self.ttk=ttk;self.root=root;self.lang=lang;self.busy=False;self.session=None;self.verdict=None;self.jobs=queue.Queue();self.closed=False;self.table_window=None;self.builder_window=None;self.lab_window=None
        root.title('ResearchForge Math — Studio (release candidate)');root.geometry('840x710');root.minsize(570,480)
        self.configure_theme()
        root.columnconfigure(0,weight=1);root.rowconfigure(0,weight=1)
        frame=ttk.Frame(root,padding=14);frame.grid(sticky='nsew');frame.columnconfigure(0,weight=1);frame.rowconfigure(7,weight=1)
        header=ttk.Frame(frame);header.grid(row=0,column=0,sticky='ew');header.columnconfigure(0,weight=1)
        ttk.Label(header,text='ResearchForge Math',font=('TkDefaultFont',17,'bold')).grid(row=0,column=0,sticky='w')
        self.language=tk.StringVar(value=lang); cb=ttk.Combobox(header,textvariable=self.language,values=('es','en'),state='readonly',width=5);cb.grid(row=0,column=1);cb.bind('<<ComboboxSelected>>',self.change_lang)
        self.notice=ttk.Label(frame,wraplength=710);self.notice.grid(row=1,column=0,sticky='ew',pady=(5,10))
        self.instructions=ttk.Label(frame,wraplength=710);self.instructions.grid(row=2,column=0,sticky='ew',pady=(0,5))
        self.presets=ttk.Combobox(frame,state='readonly');self.presets.grid(row=3,column=0,sticky='ew',pady=(0,6));self.presets.bind('<<ComboboxSelected>>',self.choose)
        self.input=tk.Text(frame,height=4,wrap='word',undo=True,font='TkFixedFont',relief='solid',borderwidth=1);self.input.grid(row=4,column=0,sticky='ew');self.input.bind('<<Modified>>',self.edited)
        toolbar=ttk.Frame(frame);toolbar.grid(row=5,column=0,sticky='ew',pady=8)
        self.run_button=ttk.Button(toolbar,command=self.start,style='Primary.TButton',width=0)
        self.verify_button=ttk.Button(toolbar,command=self.verify_current,width=0)
        self.save_button=ttk.Button(toolbar,command=self.save_current,width=0)
        self.open_button=ttk.Button(toolbar,command=self.open_session,width=0)
        self.build_button=ttk.Button(toolbar,command=self.open_builder,width=0)
        for i,b in enumerate((self.run_button,self.verify_button,self.save_button,self.open_button,self.build_button)):
            toolbar.columnconfigure(i,weight=1,uniform='action');b.grid(row=0,column=i,sticky='ew',padx=(0 if i==0 else 3,0 if i==4 else 3))
        self.status=ttk.Label(frame,wraplength=710,style='Status.TLabel');self.status.grid(row=6,column=0,sticky='ew')
        pane=ttk.Frame(frame);pane.grid(row=7,column=0,sticky='nsew',pady=(5,0));pane.columnconfigure(0,weight=1);pane.rowconfigure(0,weight=1)
        self.result=tk.Text(pane,wrap='word',state='disabled',font='TkTextFont',relief='solid',borderwidth=1);self.result.grid(row=0,column=0,sticky='nsew')
        scroll=ttk.Scrollbar(pane,orient='vertical',command=self.result.yview);scroll.grid(row=0,column=1,sticky='ns');self.result.configure(yscrollcommand=scroll.set)
        self.result.tag_configure('outcome',font=('TkDefaultFont',12,'bold'),foreground='#143a5c')
        self.copy_button=ttk.Button(frame,command=self.copy);self.copy_button.grid(row=8,column=0,sticky='w',pady=(7,0))
        self.table_button=ttk.Button(frame,command=self.open_table);self.table_button.grid(row=8,column=0,sticky='e',pady=(7,0))
        self.lab_button=ttk.Button(frame,command=self.open_lab);self.lab_button.grid(row=8,column=0,pady=(7,0))
        def action(fn):
            def handler(event):fn();return 'break'
            return handler
        def traverse(event,back=False):
            (event.widget.tk_focusPrev() if back else event.widget.tk_focusNext()).focus_set();return 'break'
        for widget in (self.input,self.result):
            widget.bind('<Tab>',traverse);widget.bind('<Shift-Tab>',lambda e:traverse(e,True));widget.bind('<ISO_Left_Tab>',lambda e:traverse(e,True))
        for keys,fn in (('<Control-Return>',self.start),('<Control-s>',self.save_current),('<Control-o>',self.open_session),('<Control-Shift-V>',self.verify_current),('<F1>',self.help)):
            root.bind(keys,action(fn))
        root.protocol('WM_DELETE_WINDOW',self.close)
        frame.bind('<Configure>',lambda e:self.resize(e.width))
        self.menu=tk.Menu(root,tearoff=False);self.help_menu=tk.Menu(self.menu,tearoff=False);self.menu.add_cascade(label='Ayuda',menu=self.help_menu);self.help_menu.add_command(label='Primeros pasos',command=self.help,accelerator='F1');self.help_menu.add_command(label='Diagnóstico',command=self.diagnostics);self.help_menu.add_command(label='Aumentar texto',command=lambda:self.text_size(1));self.help_menu.add_command(label='Reducir texto',command=lambda:self.text_size(-1));root.configure(menu=self.menu)
        self.localize();self.presets.current(0);self.choose();self.set_result(self.tr('Elegí un ejemplo o escribí una afirmación. Después presioná Analizar.','Choose an example or write a claim, then press Analyze.'));self.refresh()
        self.poll_id=self.root.after(60,self.poll)
    def configure_theme(self):
        from tkinter import font
        style=self.ttk.Style(self.root)
        if 'clam' in style.theme_names():style.theme_use('clam')
        style.configure('.',background='#f4f6f9',foreground='#172b42')
        style.configure('TButton',padding=(8,5))
        style.configure('Primary.TButton',background='#235c96',foreground='#ffffff',padding=(9,5))
        style.map('Primary.TButton',background=[('disabled','#d9e1ea'),('active','#194a7b')],foreground=[('disabled','#5b6876'),('active','#ffffff')])
        style.configure('Status.TLabel',foreground='#3e5368')
        self.root.configure(background='#f4f6f9')
        for name in ('TkDefaultFont','TkTextFont','TkFixedFont'):
            f=font.nametofont(name);f.configure(size=11)
    def text_size(self,delta):
        from tkinter import font
        for name in ('TkTextFont','TkFixedFont'):
            f=font.nametofont(name);f.configure(size=max(9,min(22,f.cget('size')+delta)))
    def tr(self,es,en):return guide.msg(self.lang,es,en)
    def resize(self,w):
        for x in (self.notice,self.instructions,self.status):x.configure(wraplength=max(300,w-30))
    def localize(self):
        self.menu.entryconfigure(0,label=self.tr('Ayuda','Help'));self.help_menu.entryconfigure(0,label=self.tr('Primeros pasos','Getting started'));self.help_menu.entryconfigure(1,label=self.tr('Diagnóstico','Diagnostics'));self.help_menu.entryconfigure(2,label=self.tr('Aumentar texto','Increase text'));self.help_menu.entryconfigure(3,label=self.tr('Reducir texto','Decrease text'))
        self.notice.configure(text=self.tr('Versión candidata · Sin Internet ni IA · Monomios y formas afines.','Release candidate · Offline, no AI · Monomials and affine forms.'))
        self.instructions.configure(text=self.tr('1. Elegí un ejemplo. 2. Editalo si querés. 3. Analizá y verificá. | = divide; !| = no divide; ^ = potencia; and/or/not = y/o/no; => = implica.','1. Choose an example. 2. Edit it if desired. 3. Analyze and verify. | = divides; !| = does not divide; ^ = power; and/or/not; => = implies.'))
        i=self.presets.current();self.presets.configure(values=[x[2 if self.lang=='es' else 3] for x in guide.PRESETS]);
        if i>=0:self.presets.current(i)
        for b,es,en in [(self.run_button,'Analizar','Analyze'),(self.verify_button,'Verificar','Verify'),(self.save_button,'Guardar','Save'),(self.open_button,'Abrir','Open'),(self.build_button,'Construir','Build'),(self.copy_button,'Copiar resultado','Copy result'),(self.table_button,'Explorar datos CSV','Explore CSV data'),(self.lab_button,'Laboratorio','Laboratory')]:b.configure(text=self.tr(es,en))
        self.status.configure(text=self.tr('Calculando…','Computing…') if self.busy else self.tr('Listo. Ctrl+Enter para analizar.','Ready. Ctrl+Enter to analyze.'))
    def change_lang(self,event=None):
        self.lang=self.language.get();self.localize()
        if self.session is not None and self.verdict is not None:self.set_result(guide.summarize(self.session,self.verdict,self.lang))
    def replace_claim(self,claim):
        self.input.configure(state='normal');self.input.delete('1.0','end');self.input.insert('1.0',claim);self.input.edit_modified(False)
    def choose(self,event=None):
        if self.busy:return
        i=self.presets.current()
        if i>=0:self.replace_claim(guide.PRESETS[i][1]);self.invalidate()
    def invalidate(self):
        self.session=None;self.verdict=None;self.set_result(self.tr('Afirmación modificada. Analizala para obtener un nuevo resultado.','Claim changed. Analyze it to obtain a new result.'));self.refresh()
    def edited(self,event=None):
        if self.input.edit_modified():
            self.input.edit_modified(False)
            if not self.busy:self.invalidate()
    def set_result(self,s):
        self.result.configure(state='normal');self.result.delete('1.0','end');self.result.insert('1.0',s)
        for i,line in enumerate(s.splitlines(),1):
            if line.startswith(('REFUTADA','REFUTED','DEMOSTRADA','PROVED','VERDADERA POR','VACUOUSLY','SIN RESULTADO','NO VERIFIED')):self.result.tag_add('outcome',f'{i}.0',f'{i}.end')
        self.result.configure(state='disabled')
    def refresh(self):
        valid=self.session is not None and self.verdict is not None and self.verdict.get('verified') is True
        self.run_button.configure(state='disabled' if self.busy else 'normal');self.open_button.configure(state='disabled' if self.busy else 'normal');self.build_button.configure(state='disabled' if self.busy else 'normal');self.verify_button.configure(state='normal' if valid and not self.busy else 'disabled');self.save_button.configure(state='normal' if valid and not self.busy else 'disabled');self.input.configure(state='disabled' if self.busy else 'normal');self.presets.configure(state='disabled' if self.busy else 'readonly')
    def task(self,fn):
        if self.busy:return
        self.busy=True;self.refresh();self.status.configure(text=self.tr('Calculando y comprobando. Límite por etapa: 30 s.','Computing and checking. Limit per stage: 30 s.'))
        self.set_result(self.tr('Ejecutando localmente…','Running locally…'))
        jobs=self.jobs
        def work():
            try:jobs.put(('ok',fn()))
            except Exception as e:jobs.put(('error',e))
        threading.Thread(target=work,daemon=True).start()
    def start(self):
        if self.busy:return
        claim=self.input.get('1.0','end-1c')
        self.session=None;self.verdict=None
        try:guide.compile_claim(claim)
        except guide.ClaimError as e:self.set_result(guide.error_text(e,self.lang));self.refresh();return
        self.task(lambda:guide.run_claim(claim))
    def verify_current(self):
        if self.busy or self.session is None:return
        s=self.session;self.task(lambda:(s,guide.replay(s)))
    def save_current(self):
        if self.busy or self.verdict is None or self.verdict.get('verified') is not True:return
        from tkinter import filedialog
        path=filedialog.asksaveasfilename(parent=self.root,defaultextension='.json',filetypes=[('ResearchForge JSON','*.json')],initialfile='researchforge-session.json',confirmoverwrite=False)
        if not path:return
        try:guide.save(Path(path),self.session);self.status.configure(text=self.tr('Certificado guardado.','Certificate saved.'))
        except (ValueError,OSError,TypeError) as e:self.status.configure(text=guide.error_text(e,self.lang))
    def open_session(self):
        if self.busy:return
        from tkinter import filedialog
        path=filedialog.askopenfilename(parent=self.root,filetypes=[('ResearchForge JSON','*.json'),('All files','*')]);
        if not path:return
        self.session=None;self.verdict=None
        def task():
            s=guide.load(Path(path));return s,guide.replay(s)
        self.task(task)
    def poll(self):
        if self.closed:return
        try:k,v=self.jobs.get_nowait()
        except queue.Empty:pass
        else:
            self.busy=False;self.session=None;self.verdict=None
            if k=='ok':
                s,verdict=v
                try:
                    result=guide.summarize(s,verdict,self.lang)
                    if verdict.get('verified') is True:
                        self.session=s;self.verdict=verdict;self.replace_claim(s['claim'])
                    self.set_result(result)
                except (ValueError,TypeError,KeyError,IndexError) as e:self.set_result(guide.error_text(e,self.lang))
            else:self.set_result(guide.error_text(v,self.lang))
            self.status.configure(text=self.tr('Listo.','Ready.'));self.refresh()
        self.poll_id=self.root.after(60,self.poll)
    def copy(self):
        self.root.clipboard_clear();self.root.clipboard_append(self.result.get('1.0','end-1c'));self.status.configure(text=self.tr('Resultado copiado.','Result copied.'))
    def help(self):
        from tkinter import messagebox
        messagebox.showinfo('ResearchForge',self.tr('Elegí un ejemplo o usá Construir. Analizar interpreta una fórmula exacta y reproduce su certificado. Guardar conserva la afirmación, solicitud y certificado. Abrir vuelve a verificarlo. Explorar CSV trabaja con registros finitos. Laboratorio permite probar las 40 operaciones. No se necesita IA ni conexión; no se certifican problemas arbitrarios.','Choose a preset or Build. Analyze interprets an exact formula and replays its certificate. Save stores the claim, request and certificate. Open verifies it again. Explore CSV works with finite records. Laboratory demonstrates all 40 operations. No AI or internet is needed; arbitrary problems are not certified.'),parent=self.root)
    def diagnostics(self):
        from tkinter import messagebox
        from . import checkup
        messagebox.showinfo('ResearchForge',checkup.describe(checkup.status(),self.lang),parent=self.root)
    def open_builder(self):
        if self.busy:return
        from .builder import Builder
        def apply(claim):self.replace_claim(claim);self.invalidate()
        self.builder_window=Builder(self.root,self.lang,apply)
    def open_table(self):
        if self.table_window is not None and not self.table_window.closed:self.table_window.window.lift();return
        from .tablestudio import TableStudio
        self.table_window=TableStudio(self.root,self.lang)
    def open_lab(self):
        if self.lab_window is not None and not self.lab_window.closed:self.lab_window.window.lift();return
        from .labstudio import LabStudio
        self.lab_window=LabStudio(self.root,self.lang)
    def close(self):
        if self.busy or (self.table_window is not None and self.table_window.busy) or (self.lab_window is not None and self.lab_window.busy):
            from tkinter import messagebox
            messagebox.showinfo('ResearchForge',self.tr('Esperá a que termine el cálculo antes de cerrar.','Wait for the current calculation to finish before closing.'),parent=self.root);return
        if self.table_window is not None and not self.table_window.closed:self.table_window.close()
        if self.lab_window is not None and not self.lab_window.closed:self.lab_window.close()
        self.closed=True;self.root.after_cancel(self.poll_id);self.root.destroy()

def main(argv=None):
    p=argparse.ArgumentParser(prog='researchforge-math studio');p.add_argument('--lang',choices=['es','en'],default='es');a=p.parse_args(argv)
    try:import tkinter as tk
    except ImportError:
        print(guide.msg(a.lang,'Tk no está instalado. Usá: python -m researchforge_math guide','Tk is not installed. Use: python -m researchforge_math guide'),file=sys.stderr);return 2
    try:root=tk.Tk()
    except tk.TclError:
        print(guide.msg(a.lang,'No hay pantalla gráfica disponible. Usá: python -m researchforge_math guide','No graphical display available. Use: python -m researchforge_math guide'),file=sys.stderr);return 2
    Studio(root,a.lang);root.mainloop();return 0
