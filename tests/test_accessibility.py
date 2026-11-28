import copy,csv,io,itertools,json,random,subprocess,sys,tempfile,unittest
from pathlib import Path
from researchforge_math import guide,tableguide,wire,api,builder,lab,checkup,forms

class GuideTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sessions={name:guide.run_claim(claim) for name,claim,_,_ in guide.PRESETS}
    def test_all_presets(self):
        for name,expected in [('product',4),('powers',4),('deep',480)]:
            s,v=self.sessions[name];self.assertIs(v['verified'],True);self.assertEqual(s['report']['result']['queries'][0]['witness']['modulus'],expected)
            self.assertIn(f'm = {expected}',guide.summarize(s,v,'en'))
        for name in ('true','power-two'):
            s,v=self.sessions[name];self.assertIs(v['verified'],True);self.assertIn('DEMOSTRADA',guide.summarize(s,v))
        s,v=self.sessions['vacuous'];self.assertIn('PREMISA IMPOSIBLE',guide.summarize(s,v));self.assertNotIn('DEMOSTRADA en',guide.summarize(s,v))
    def test_unicode_and_spanish(self):
        self.assertEqual(guide.compile_claim('(m ∣ x y m ∣ y) ⇒ m² ∣ x·y'),guide.compile_claim('(m | x and m | y) => m^2 | x*y'))
        self.assertEqual(guide.compile_claim('m ∤ x o no (m ∣ y)'),guide.compile_claim('m !| x or not (m | y)'))
    def test_precedence_and_duplicates(self):
        q=guide.compile_claim('m | x*x or m | y and not m | z => m^2 | x^2');self.assertEqual(q['queries'][0],['implies',['or',0,['and',1,['not',2]]],3]);self.assertEqual(q['request']['atoms'][0],[2,0,0,1]);self.assertEqual(len(guide.compile_claim('m | x*x => m | x^2')['request']['atoms']),1)
        self.assertEqual(guide.compile_claim('m|x => m|y => m|z')['queries'][0],['implies',0,['implies',1,2]])
    def test_invalid_and_bounded(self):
        for s in ['', 'm|x^2+y','m|x^0','m^0|x','m|x^7','m|x*x^6','m|w','m | 65','m | x; import os','__import__("os")','m|x =>','m|x)', 'm | x or '*35+'m|y','('*20+'m|x'+')'*20,'m|x and m|y and m|z and m|x^2 and m|y^2 and m|z^2 and m^2|x',' '*513]:
            with self.subTest(s=s):
                with self.assertRaises(guide.ClaimError):guide.compile_claim(s)
    def test_builder_no_code(self):
        s=builder.compose([('m','|','x*y')],[('m','|','x'),('m','|','y')]);self.assertEqual(guide.compile_claim(s),guide.compile_claim(guide.PRESETS[0][1]))
        with self.assertRaises(ValueError):builder.compose([('m','|','x^2')],[('m','|','x+y')])
        with self.assertRaises(ValueError):builder.compose([('m','|','__import__')],[('m','|','x')])
    def test_weighted_presets_and_normalization(self):
        for name,expected in [('sum','DEMOSTRADA'),('affine-false','m = 2'),('affine-impossible','PREMISA IMPOSIBLE')]:
            s,v=self.sessions[name];self.assertTrue(v['verified']);self.assertEqual(s['request']['kind'],'weighted');self.assertIn(expected,guide.summarize(s,v))
        a=guide.compile_claim('m² ∣ (2*x - 3*y + 4) => m ∣ -2*x + 3*y - 4')
        self.assertEqual(a['request']['atoms'],[{'form':[2,-3,4],'power':2},{'form':[2,-3,4],'power':1}]);self.assertEqual(a['kind'],'weighted')
        for m,x,y in itertools.product(range(2,6),range(-3,4),range(-3,4)):
            self.assertEqual(guide.evaluate(a['queries'][0],m,[x,y],a['request']['atoms']),((2*x-3*y+4)%m**2!=0 or (-2*x+3*y-4)%m==0))
        self.assertEqual(guide.compile_claim('m|x+y-y')['kind'],'divisibility')
        self.assertEqual(guide.compile_claim('m|x-x')['kind'],'weighted')
        self.assertEqual(guide.compile_claim('m|x-y or m|y-x')['request']['atoms'],[{'form':[1,-1,0],'power':1}])
        for bad in ('m|2*x*y','m|x^2+y','m|x+y => m|x^2','m|x+65','m|x*(y+z)','m|x+y+','m|x--y'):
            with self.assertRaises(guide.ClaimError):guide.compile_claim(bad)
    def test_exact_semantics_negative_zero(self):
        q=guide.compile_claim('(m|x^2 and m!|y) => m^2|x*y');f=q['queries'][0];a=q['request']['atoms']
        for m,x,y in itertools.product(range(2,10),range(-5,6),range(-5,6)):
            self.assertEqual(guide.evaluate(f,m,[x,y],a),not (x*x%m==0 and y%m!=0) or x*y%(m*m)==0)
    def test_save_reload_tamper(self):
        s,v=self.sessions['product'];self.assertTrue(v['verified'])
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'sesión con espacios.json';guide.save(p,s);self.assertEqual(guide.load(p),s);self.assertTrue(guide.replay(guide.load(p))['verified'])
            with self.assertRaises(FileExistsError):guide.save(p,s)
        for mutate in (lambda a:a.update(claim='m|x'),lambda a:a['request']['queries'].append(0),lambda a:a['report']['result']['queries'][0]['witness'].update(modulus=8),lambda a:a['report'].update(mode='prime')):
            bad=copy.deepcopy(s);mutate(bad);bad['report']['result_sha256']=wire.digest(bad['report']['result']);self.assertIs(guide.replay(bad)['verified'],False)
    def test_explanation_patterns_and_remainder(self):
        for name,count in [('product',1),('sum',0),('vacuous',0)]:
            s,v=self.sessions[name];text=guide.summarize(s,v);self.assertIn('Patrones que falsan la afirmación: '+str(count),text)
        self.assertIn('4 mod 4 = 0',guide.summarize(*self.sessions['product']));self.assertIn('Patrones que cumplen la premisa: 0',guide.summarize(*self.sessions['vacuous']))
    def test_inconclusive_not_proof(self):
        s,v=self.sessions['product'];text=guide.summarize(s,{'verified':False});self.assertIn('SIN RESULTADO VERIFICADO',text);self.assertNotIn('REFUTADA',text)
    def test_preserve_rc1_envelope(self):
        # New frontends are outside the pinned mathematical execution interface.
        from researchforge_math.integrity import interface_fingerprint,inventory
        self.assertEqual(len(inventory()),68);self.assertEqual(self.sessions['product'][0]['report']['interface_sha256'],interface_fingerprint())
    def test_cli_language_and_exit(self):
        def call(*args):return subprocess.run([sys.executable,'-B','-m','researchforge_math','guide',*args],capture_output=True,text=True,timeout=60)
        r=call('--preset','product','--lang','en');self.assertEqual(r.returncode,0);self.assertIn('REFUTED',r.stdout)
        r=call('--claim','m|x / y','--lang','es');self.assertEqual(r.returncode,2);self.assertIn('Símbolo desconocido',r.stderr)
        r=call('--claim','m|x','--seconds','0.05');self.assertIn(r.returncode,(0,3))
    def test_parser_fuzz_no_crash(self):
        rng=random.Random(2813);alphabet='mxyz^|!()+-&=><12345 and or not ∣∤⇒¬∧∨²³\n\t'
        for _ in range(6000):
            s=''.join(rng.choices(alphabet,k=rng.randrange(1,100)))
            try:q=guide.compile_claim(s)
            except guide.ClaimError:continue
            self.assertLessEqual(len(q['request']['atoms']),6)

class TableTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):cls.session,cls.verdict=tableguide.run_table(tableguide.demo_data())
    def test_observation_small_and_unicode(self):
        data='tamaño,clase\n2,0\n2,1\n'.encode();s,v=tableguide.run_table(data,target='clase',analysis='observe');self.assertTrue(v['verified']);self.assertEqual(s['report']['result']['refuted_feature_subsets'],2);self.assertTrue(tableguide.replay(s)['verified']);self.assertIn('Ni siquiera todos',tableguide.summarize(s,v));self.assertIn('does not certify label correctness',tableguide.summarize(s,v,'en'))
    def test_audit_and_disjoint(self):
        data=tableguide.demo_data();ch=tableguide.demo_challenge();s,v=tableguide.run_audit(data,ch,limit=100);self.assertTrue(v['verified']);self.assertTrue(tableguide.replay(s)['verified']);self.assertEqual(sum(s['report']['result']['summary']['counts'].values()),100);self.assertIn('Demostraciones universales: 0',tableguide.summarize(s,v));self.assertIn('not necessarily independent',tableguide.summarize(s,v,'en'))
        with self.assertRaises(tableguide.TableError):tableguide.run_audit(data,data,limit=100)
        bad=copy.deepcopy(s);bad['request']['challenge']['rows'][0]=bad['request']['training']['rows'][0];self.assertFalse(tableguide.replay(bad)['verified'])
        bad=copy.deepcopy(s);bad['report']['result']['summary']['counts']['REFUTED_CHALLENGE']+=1;bad['report']['result_sha256']=wire.digest(bad['report']['result']);self.assertFalse(tableguide.replay(bad)['verified'])
    def test_demo_and_scope(self):
        self.assertIs(self.verdict['verified'],True);r=self.session['report']['result'];self.assertEqual(r['summary']['generated'],1000);self.assertEqual(r['summary']['universal_proofs'],0);self.assertIn('Demostraciones universales: 0',tableguide.summarize(self.session,self.verdict));self.assertIn('NOT proved',tableguide.summarize(self.session,self.verdict,'en'))
    def test_utf8_bom_and_delimiter(self):
        data=tableguide.demo_data();self.assertEqual(tableguide.parse_csv(data),tableguide.parse_csv(b'\xef\xbb\xbf'+data.replace(b',',b';'),delimiter=';'))
    def test_invalid_csv(self):
        good=tableguide.demo_data()
        for b in [b'',b'\xff',b'x,x,target\n1,2,0',b'x,target\n=1,0',b'x,target\n1.5,0',b'x,target\n1,2',b'x,target\n1,0\n1,1',b'x,target\n1,0',b'x,target\n'+b'1,0\n'*2001,good+b'"oops',good+b'1,2,3\n',b'x,other\n1,0']:
            with self.subTest(b=b[:50]):
                with self.assertRaises(tableguide.TableError):tableguide.parse_csv(b)
    def test_session_mutation(self):
        self.assertTrue(tableguide.replay(self.session)['verified']);s=copy.deepcopy(self.session);s['report']['result']['summary']['generated']+=1;s['report']['result_sha256']=wire.digest(s['report']['result']);self.assertFalse(tableguide.replay(s)['verified']);s=copy.deepcopy(self.session);s['request']['rows'][0][-1]^=1;self.assertFalse(tableguide.replay(s)['verified'])
    def test_file_write(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'table.json';tableguide.save(p,self.session);self.assertTrue(tableguide.replay(tableguide.load(p))['verified'])
            with self.assertRaises(FileExistsError):tableguide.save(p,self.session)
    def test_csv_fuzz(self):
        rng=random.Random(3)
        for _ in range(1500):
            data=bytes(rng.randrange(256) for _ in range(rng.randrange(1,100)))
            try:tableguide.parse_csv(data)
            except tableguide.TableError:pass

class LabAndCheckupTests(unittest.TestCase):
    def test_form_defaults_and_bounds(self):
        from researchforge_math.cli import bundled_example
        for mode,(name,fields) in forms.SCHEMAS.items():
            q=forms.parse(mode,forms.defaults(mode));self.assertEqual(q,bundled_example(name),mode)
        for mode,field,value in [('prime','prime','__import__(os)'),('rooted-hunt','stop','2048'),('linear','forms','1,2,3'),('weighted','atoms','1,0,1,9'),('threshold','rows','0,0,2\n1,0,1'),('alternation','records','1,0\n0,1'),('valuation','goal','1,2,0')]:
            d=forms.defaults(mode);d[field]=value
            with self.assertRaises(forms.FormError):forms.parse(mode,d)
        d=forms.defaults('prime');d['prime']='101';s,v=lab.run_request('prime',forms.parse('prime',d));self.assertTrue(v['verified'])
    def test_headless_form_cli(self):
        cmd=[sys.executable,'-B','-m','researchforge_math','lab','--configure','prime','--field','prime=101','--lang','en'];r=subprocess.run(cmd,capture_output=True,text=True,timeout=30);self.assertEqual(r.returncode,0,r.stderr);self.assertIn('Certified prime: 101',r.stdout)
        cmd=[sys.executable,'-B','-m','researchforge_math','lab','--configure','prime'];r=subprocess.run(cmd,input='103\n',capture_output=True,text=True,timeout=30);self.assertEqual(r.returncode,0,r.stderr);self.assertIn('Primo certificado: 103',r.stdout)
    def test_export_records_interoperability(self):
        s,v=lab.run_recipe('gtc-dataset');self.assertTrue(v['verified'])
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'trees.csv';info=lab.export_records(s,p);self.assertEqual(info,{'records':36,'target':'root_zero'})
            t,v=tableguide.run_table(p.read_bytes(),target='root_zero',analysis='observe');self.assertTrue(v['verified']);self.assertEqual(t['report']['result']['refuted_feature_subsets'],76)
            with self.assertRaises(FileExistsError):lab.export_records(s,p)
            bad=copy.deepcopy(s);bad['report']['result']['rows'][0][-1]^=1
            with self.assertRaises(ValueError):lab.export_records(bad,Path(d)/'bad.csv')
        s,v=lab.run_recipe('audit');self.assertTrue(v['verified']);self.assertEqual(lab.records(s,'challenge')['rows'],s['request']['challenge']['rows'])
    def test_lab_bank_session(self):
        s,v=lab.run_recipe('divisibility');self.assertTrue(v['verified']);self.assertEqual(set(lab.DIRECT)|lab.BANK_MODES|lab.SPECIAL,set(api.MODES));
        with tempfile.TemporaryDirectory() as d:
            p=Path(d)/'bank.json';lab.save(p,s);self.assertEqual(lab.load_bank(p,'divisibility'),s['report'])
            with self.assertRaises(ValueError):lab.load_bank(p,'weighted')
        ss,v=lab.run_recipe('lean-crt');self.assertTrue(v['verified']);self.assertIn('NO ES VERIFICACIÓN EN LEAN',lab.summary(ss,v))
        bad=copy.deepcopy(ss);bad['report']['result']['source']='';self.assertFalse(lab.replay(bad)['verified'])
    def test_checkup(self):
        r=checkup.status(self_test=True);self.assertTrue(r['integrity_ok']);self.assertTrue(r['divisibility_demo_passed']);self.assertTrue(r['table_demo_passed']);self.assertFalse(r['network_required']);self.assertFalse(r['tk_display_tested'])

if __name__=='__main__':unittest.main()
