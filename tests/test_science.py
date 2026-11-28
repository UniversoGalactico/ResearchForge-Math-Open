"""Independent reference, scope, tamper and CLI tests. No Lean runtime required."""
import copy,json,os,subprocess,sys,tempfile,unittest
from pathlib import Path
from researchforge_math import api,science,scientific_lean,scientific_reference as R,wire,cli
from researchforge_math.integrity import HERE
from researchforge_math.registry import MODES

def ex(n):return cli.bundled_example(n)
def change(r,fn):
    z=copy.deepcopy(r);fn(z['result']);z['result_sha256']=wire.digest(z['result']);return z
class Science(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.q=ex('crt-false');cls.r=api.run('crt',cls.q)
        cls.oq=ex('observe');cls.o=api.run('observe',cls.oq)
        cls.mq=ex('modular');cls.m=api.run('modular',cls.mq)
        cls.bq=ex('divisibility-small');cls.b=api.run('divisibility',cls.bq)
    def agree(self,mode,q,bank=None,kind='divisibility',cap=1000000,expected='REFERENCE_AGREES'):
        r=api.run(mode,q,bank=bank,kind=kind);z=science.audit(q,r,bank=bank,max_work=cap)
        self.assertEqual(z['status'],'AUDIT_AVAILABLE',(mode,z));self.assertEqual(z['reference']['status'],expected,(mode,z));self.assertFalse(z['kernel_checked']);self.assertFalse(z['authorship_or_original_problem_translation_checked']);return r,z
    def test_registry(self):self.assertEqual(set(science.REFERENCE_MODES),{m for m,v in MODES.items() if v.verifier!='export'})
    def test_exact_refutation(self):
        z=science.audit(self.q,self.r);self.assertEqual(z['reference']['status'],'REFERENCE_AGREES');self.assertEqual(z['literal_status'],'REFUTED_INTEGER_SEQUENT');self.assertEqual(len(z['reference_source_sha256']),64);self.assertFalse(z['all_telemetry_verified'])
    def test_proof(self):self.agree('crt',ex('crt-true'))
    def test_vacuous(self):
        q={'guards':[[['x',0,0],'mod',2,0],[['x',0,0],'mod',2,1]],'target':[['x',0,0],'mod',3,0],'truth':1};r,z=self.agree('crt',q);self.assertEqual(z['literal_status'],'PROVED_VACUOUS_SEQUENT');self.assertEqual(z['reference']['premise_support'],0)
    def test_incomplete_budget(self):
        q=ex('crt-true');r=api.run('crt',q);z=science.audit(q,r,max_work=1);self.assertNotEqual(z['reference']['status'],'REFERENCE_AGREES')
    def test_fake_mathematical_witness(self):
        z=change(self.r,lambda r:r['witness'].__setitem__('1',3));self.assertEqual(science.audit(self.q,z)['status'],'NO_VERIFIED_CERTIFICATE')
    def test_fake_scope_envelope(self):
        z=copy.deepcopy(self.r);z['scope']='GTC_PROVED';self.assertEqual(science.audit(self.q,z)['status'],'NO_VERIFIED_CERTIFICATE')
    def test_fake_result_hash(self):
        z=copy.deepcopy(self.r);z['result_sha256']='0'*64;self.assertEqual(science.audit(self.q,z)['status'],'NO_VERIFIED_CERTIFICATE')
    def test_observe_telemetry_not_core(self):
        z=change(self.o,lambda r:r.update(scope='GTC_PROVED',opposite_pairs=999));self.assertTrue(api.verify(self.oq,z)['verified']);a=science.audit(self.oq,z);self.assertEqual(a['status'],'UNTRUSTED_DESCRIPTIVE_FIELDS');self.assertEqual(a['claim_scope'],'DECLARED_RECORDS_ONLY');self.assertEqual(set(a['descriptive_field_issues']),{'observe.scope','observe.opposite_pairs'})
    def test_crt_components(self):
        z=change(self.r,lambda r:r['components'][0].update(ranges=[999]*len(r['components'][0]['ranges'])));self.assertTrue(api.verify(self.q,z)['verified']);a=science.audit(self.q,z);self.assertEqual(a['status'],'UNTRUSTED_DESCRIPTIVE_FIELDS');self.assertIn('crt.component_semantics',a['descriptive_field_issues'])
    def test_crt_nodes(self):
        z=change(self.r,lambda r:r.update(nodes=-1));self.assertTrue(api.verify(self.q,z)['verified']);self.assertIn('crt.nodes_or_cap',science.audit(self.q,z)['descriptive_field_issues'])
    def test_modular_telemetry(self):
        z=change(self.m,lambda r:r.update(combine_operations=99999));self.assertTrue(api.verify(self.mq,z)['verified']);self.assertIn('modular.combine_operations',science.audit(self.mq,z)['descriptive_field_issues'])
    def test_banks(self):
        for m,n in [('divisibility','divisibility-small'),('modular','modular'),('linear','linear-small'),('affine','affine-small'),('weighted','weighted-small')]:
            with self.subTest(mode=m):self.agree(m,ex(n))
    def test_observe(self):self.agree('observe',self.oq)
    def test_threshold(self):self.agree('threshold',ex('threshold'))
    def test_alternation(self):self.agree('alternation',ex('alternation'))
    def test_valuation_and_sharp(self):
        for m in ('valuation','sharp'):self.agree(m,ex(m))
    def test_ideal(self):self.agree('ideal',ex('ideal'))
    def test_prime(self):self.agree('prime',ex('prime'))
    def test_large_prime(self):
        q={'prime':2147483647};r=api.run('prime',q);z=science.audit(q,r,max_work=100);self.assertEqual(z['reference']['status'],'REFERENCE_AGREES');self.assertIn('order',z['reference']['method'])
    def test_rooted_family(self):
        for m,n in [('rooted-factor','rooted-factor'),('rooted-hunt','rooted-hunt'),('rooted-bank','rooted-bank'),('hybrid','hybrid_large'),('hybrid-padic','hybrid_padic'),('gtc-dataset','gtc-dataset')]:
            with self.subTest(mode=m):
                r,z=self.agree(m,ex(n),cap=10000000);self.assertEqual(z['claim_scope'],'RESTRICTED_ROOT_ZERO_NOT_GTC')
    def test_rooted_hunt_request_binding(self):
        q=ex('rooted-hunt');r=api.run('rooted-hunt',q);wrong={'start':4,'stop':5};z=copy.deepcopy(r);z['request_sha256']=wire.digest(wrong)
        # The unified adapter already binds the search interval. The separate
        # reference independently rejects the same invalid association.
        self.assertFalse(api.verify(wrong,z)['verified']);self.assertEqual(science.audit(wrong,z)['status'],'NO_VERIFIED_CERTIFICATE');ok,details=R.rooted_collision('rooted-hunt',wrong,z['result'],10000000);self.assertFalse(ok);self.assertEqual(details['coverage'],'collision outside declared search interval')
    def test_asymptotic(self):self.agree('asymptotic',ex('asymptotic'))
    def test_consumers(self):
        for m,q in [('basis',self.bq),('discover',self.bq),('decide',ex('decide')),('concept',ex('concept')),('gaps',self.bq),('minimum-modulus',self.bq)]:
            with self.subTest(mode=m):self.agree(m,q,bank=self.b)
    def test_minimum_and_ranked(self):
        mi=api.run('minimum-modulus',self.bq,bank=self.b)['result'];self.agree('ranked',{'request':self.bq,'minimum_report':mi,'top':5},bank=self.b);self.agree('smallest-counterexample',{'request':self.bq,'minimum_report':mi,'formula':ex('decide')['formula']},bank=self.b)
    def test_pipeline(self):self.agree('pipeline',ex('demo'))
    def test_finite_campaign(self):
        q=ex('campaign');q['limit']=300;r,z=self.agree('campaign',q);self.assertEqual(z['claim_scope'],'DECLARED_RECORDS_ONLY');self.agree('refine',{'request':q,'base':r['result'],'max_parents':10,'max_new':20,'per_parent':3})
    def test_box(self):self.agree('box',ex('box'),cap=10000000)
    def test_frozen(self):
        q=ex('campaign');q['limit']=300;f,_=self.agree('freeze',q);ch={**q,'rows':[[x,y,int(x*y%6==0)] for x in range(5,9) for y in range(-4,5)]};req={'training':q,'challenge':ch,'frozen':f['result']};a,_=self.agree('audit',req);self.agree('periodic',{**req,'audit':a['result'],'target':[['prod',0,1],'mod',6,0],'limit':20},cap=1000000)
    def test_cut_sources(self):
        q={'features':['x','y','ok'],'target':'ok','rows':[[x,y,int(x+y>=0)] for x in range(-4,5) for y in range(-4,5)],'limit':2000};c=api.run('campaign',q)['result'];i=next(i for i,l in enumerate(c['laws']) if l['target']==1 and len(l['guards'])==1 and c['atoms'][l['guards'][0]]==['ge',[[0,1],[1,1]],1,0]);req={'request':q,'campaign':c,'domain':[],'target':[1,1,0],'law':i};r,_=self.agree('prove',req);s=scientific_lean.export(req,r);self.assertIn('SOURCE ONLY',s);self.assertIn('theorem linear_',s);req.pop('law');req['limit']=3;r,_=self.agree('prove-batch',req);self.assertIn('#print axioms',scientific_lean.export(req,r))
    def test_lean_source_not_kernel(self):
        s=scientific_lean.export(self.q,self.r);self.assertIn('SOURCE ONLY',s);self.assertIn('theorem counterexample',s)
        q=ex('valuation');r=api.run('valuation',q);s=scientific_lean.export(q,r);self.assertIn('divisibility reduction not formalized',s)
    def test_unsupported_lean_and_tamper(self):
        with self.assertRaises(scientific_lean.Unsupported):scientific_lean.export(self.oq,self.o)
        with self.assertRaises(scientific_lean.Unsupported):scientific_lean.export(self.q,change(self.r,lambda z:z['witness'].__setitem__('1',3)))
    def test_source_export_scope(self):
        q=ex('crt-true');r=api.run('crt',q);req=[{**q,'result':r['result']}];z=api.run('lean-crt',req);a=science.audit(req,z);self.assertEqual(a['reference']['status'],'NO_INDEPENDENT_REFERENCE_FOR_MODE');self.assertEqual(a['claim_scope'],'SOURCE_ONLY_NOT_KERNEL_CHECKED')
    def test_cli_no_overwrite(self):
        with tempfile.TemporaryDirectory() as d:
            p=Path(d);q=p/'q.json';r=p/'r.json';q.write_bytes(wire.encode(self.q));r.write_bytes(wire.encode(self.r));o=p/'audit.json';a=subprocess.run([sys.executable,'-B','-m','researchforge_math','science',str(q),str(r),'--output',str(o)],capture_output=True,timeout=30);self.assertEqual(a.returncode,0,a.stderr);old=o.read_bytes();a=subprocess.run([sys.executable,'-B','-m','researchforge_math','science',str(q),str(r),'--output',str(o)],capture_output=True,timeout=30);self.assertNotEqual(a.returncode,0);self.assertEqual(o.read_bytes(),old)
    def test_invalid_work(self):
        for n in (0,-1,True,science.MAX_WORK+1):
            with self.assertRaises(ValueError):science.audit(self.q,self.r,max_work=n)
if __name__=='__main__':unittest.main()
