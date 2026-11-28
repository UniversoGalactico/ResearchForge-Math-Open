"""Real Tk event loop tests. Skip when Tcl/Tk or display is unavailable."""
import tempfile,time,unittest,gc
from pathlib import Path
from unittest.mock import patch
from researchforge_math import guide,tableguide,lab
try:
    import tkinter as tk
    from researchforge_math.studio import Studio
except ImportError:tk=None

@unittest.skipIf(tk is None,'Tk unavailable')
class StudioTests(unittest.TestCase):
    def setUp(self):
        try:self.root=tk.Tk()
        except tk.TclError:self.skipTest('graphical display unavailable')
        self.app=Studio(self.root);self.root.update()
    def tearDown(self):
        if hasattr(self,'root'):
            try:
                if not self.app.closed:self.app.close()
            except tk.TclError:pass
            del self.app;del self.root;gc.collect()
    def wait_task(self,app):
        deadline=time.monotonic()+65
        while app.busy and time.monotonic()<deadline:
            # Process real UI events until the worker result is available.
            self.root.tk.dooneevent(0)
        self.assertFalse(app.busy,'worker did not finish')
        self.root.update()
    def test_claim_flow_save_reopen_and_edit(self):
        a=self.app;a.start();self.wait_task(a);self.assertIs(a.verdict['verified'],True);self.assertIn('m = 4',a.result.get('1.0','end'))
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'sesión.json'
            with patch('tkinter.filedialog.asksaveasfilename',return_value=str(f)):a.save_current()
            self.assertTrue(f.exists());self.assertTrue(guide.replay(guide.load(f))['verified'])
            a.input.insert('end',' ');self.root.update();self.assertIsNone(a.session);self.assertEqual(str(a.save_button['state']),'disabled')
            with patch('tkinter.filedialog.askopenfilename',return_value=str(f)):a.open_session()
            self.wait_task(a);self.assertTrue(a.verdict['verified']);self.assertEqual(a.input.get('1.0','end-1c'),guide.PRESETS[0][1])
        a.language.set('en');a.change_lang();self.assertIn('REFUTED',a.result.get('1.0','end'))
        a.verify_current();self.wait_task(a);self.assertTrue(a.verdict['verified'])
    def test_invalid_claim(self):
        a=self.app;a.replace_claim('m | x / y');self.root.update();a.start();self.assertFalse(a.busy);self.assertIn('Símbolo desconocido',a.result.get('1.0','end'));self.assertIsNone(a.session)
    def test_table_flow(self):
        a=self.app;a.open_table();t=a.table_window;self.root.update();t.start();self.wait_task(t);self.assertTrue(t.verdict['verified']);self.assertIn('Demostraciones universales: 0',t.result.get('1.0','end'))
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'data-session.json'
            with patch('tkinter.filedialog.asksaveasfilename',return_value=str(f)):t.save()
            self.assertTrue(tableguide.replay(tableguide.load(f))['verified']);t.target.set('missing');self.assertIsNone(t.session)
            with patch('tkinter.filedialog.askopenfilename',return_value=str(f)):t.open_cert()
            self.wait_task(t);self.assertTrue(t.verdict['verified']);self.assertEqual(t.target.get(),'target')
        t.close();self.assertTrue(t.closed);a.close()
    def test_audit_flow(self):
        a=self.app;a.open_table();t=a.table_window;t.analysis.set('audit');t.limit.set('100');t.start();self.wait_task(t);self.assertTrue(t.verdict['verified']);self.assertIn('Filas de contraste: 36',t.result.get('1.0','end'));self.assertIsNotNone(t.challenge)
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'audit.json'
            with patch('tkinter.filedialog.asksaveasfilename',return_value=str(f)):t.save()
            t.example();self.assertEqual(t.analysis.get(),'campaign')
            with patch('tkinter.filedialog.askopenfilename',return_value=str(f)):t.open_cert()
            self.wait_task(t);self.assertTrue(t.verdict['verified']);self.assertEqual(t.analysis.get(),'audit');self.assertIsNotNone(t.challenge)
    def test_custom_form_flow(self):
        a=self.app;a.open_lab();l=a.lab_window;l.selected.current(l.modes.index('prime'));l.changed();l.configure_problem();ed=l.editor;w=ed.fields['prime'][1];w.delete(0,'end');w.insert(0,'101');ed.submit();self.wait_task(l);self.assertTrue(l.verdict['verified']);self.assertEqual(l.session['request'],{'prime':101})
    def test_lab_csv_export(self):
        a=self.app;a.open_lab();l=a.lab_window;l.selected.current(l.modes.index('gtc-dataset'));l.changed();l.start_example();self.wait_task(l);self.assertTrue(l.verdict['verified'])
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'records.csv'
            with patch('tkinter.filedialog.asksaveasfilename',return_value=str(f)):l.export_csv()
            self.wait_task(l);self.assertTrue(f.exists());self.assertIn('CSV guardado: 36',l.status.cget('text'));self.assertEqual(l.mode(),'gtc-dataset')
    def test_lab_flow(self):
        a=self.app;a.open_lab();l=a.lab_window;l.selected.current(l.modes.index('lean-crt'));l.changed();l.start_example();self.wait_task(l);self.assertTrue(l.verdict['verified']);self.assertIn('NO ES VERIFICACIÓN EN LEAN',l.result.get('1.0','end'))
        with tempfile.TemporaryDirectory() as d:
            f=Path(d)/'lab.json'
            with patch('tkinter.filedialog.asksaveasfilename',return_value=str(f)):l.save()
            l.changed();self.assertIsNone(l.session)
            with patch('tkinter.filedialog.askopenfilename',return_value=str(f)):l.open_session()
            self.wait_task(l);self.assertTrue(l.verdict['verified']);self.assertEqual(l.mode(),'lean-crt')
    def test_builder_flow(self):
        a=self.app;a.open_builder();b=a.builder_window;self.root.update();b.submit();self.root.update();self.assertEqual(a.input.get('1.0','end-1c'),guide.PRESETS[0][1]);a.start();self.wait_task(a);self.assertTrue(a.verdict['verified'])
    def test_minimum_geometry(self):
        self.root.geometry('570x480');self.root.update();a=self.app
        for lang in ('es','en'):
            a.language.set(lang);a.change_lang();self.root.update()
            for b in (a.run_button,a.verify_button,a.save_button,a.open_button,a.copy_button,a.table_button,a.build_button,a.lab_button):
                self.assertTrue(b.winfo_ismapped());self.assertLessEqual(b.winfo_rootx()+b.winfo_width(),self.root.winfo_rootx()+self.root.winfo_width());self.assertGreaterEqual(b.winfo_width(),b.winfo_reqwidth(),(lang,b.cget('text')))

if __name__=='__main__':unittest.main()
