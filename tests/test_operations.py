"""End-to-end coverage of every registered operation, including source exporters."""
import copy,json,unittest
from researchforge_math.api import run,verify
from researchforge_math.registry import MODES
from researchforge_math.wire import digest
from researchforge_math.integrity import HERE
EX=HERE/'examples'
def read(n):return json.loads((EX/(n+'.json')).read_text())
def raw(r):return r['result']
def mutated(r,fn):
    z=copy.deepcopy(r);fn(z['result']);z['result_sha256']=digest(z['result']);return z
def assign(k,v):return lambda r:r.__setitem__(k,v)
class AllOperations(unittest.TestCase):
    def test_all_operations(self):
        seen=set();rows=[];reports={}
        def test(mode,q,*,bank=None,kind='divisibility',cap=None,mutation=None,expected=None,seconds=40):
            r=run(mode,q,bank=bank,kind=kind,cap=cap,seconds=seconds);v=verify(q,r,bank=bank,seconds=seconds)
            self.assertTrue(v['verified'],(mode,r['status'],str(r['result'])[:500],v))
            if expected is not None:self.assertEqual(r['status'],expected)
            if mutation is not None:
                bad=mutated(r,mutation);self.assertFalse(verify(q,bad,bank=bank,seconds=seconds)['verified'],(mode,'mutated certificate accepted'))
            rows.append((mode,r['status']));seen.add(mode);reports[mode]=r
            print('OK',mode,r['status'],flush=True)
            return r
        modes={
          'crt':('crt-false',lambda r:r['witness'].__setitem__('1',3)),
          'valuation':('valuation',assign('request_sha256','0'*64)),
          'sharp':('sharp',assign('integer_exponent',999)),
          'observe':('observe',assign('refuted_feature_subsets',999)),
          'threshold':('threshold',assign('request_sha256','0'*64)),
          'alternation':('alternation',assign('request_sha256','0'*64)),
          'divisibility':('divisibility-small',assign('global_patterns',[])),
          'modular':('modular',assign('request_sha256','0'*64)),
          'linear':('linear-small',assign('request_sha256','0'*64)),
          'affine':('affine-small',assign('request_sha256','0'*64)),
          'weighted':('weighted-small',assign('request_sha256','0'*64)),
          'ideal':('ideal',assign('request_sha256','0'*64)),
          'pipeline':('demo',assign('request_sha256','0'*64)),
          'prime':('prime',assign('root',4)),
          'rooted-factor':('rooted-factor',assign('divisor_count',999)),
          'rooted-hunt':('rooted-hunt',assign('m',439)),
          'rooted-bank':('rooted-bank',assign('request_sha256','0'*64)),
          'hybrid':('hybrid_large',assign('request_sha256','0'*64)),
          'hybrid-padic':('hybrid_padic',assign('request_sha256','0'*64)),
          'asymptotic':('asymptotic',assign('request_sha256','0'*64)),
        }
        for mode,(example,mutation) in modes.items():test(mode,read(example),mutation=mutation)
        b=reports['divisibility'];q=read('divisibility-small')
        mi=test('minimum-modulus',q,bank=b,mutation=assign('request_sha256','0'*64))
        test('gaps',q,bank=b,mutation=assign('request_sha256','0'*64))
        test('basis',q,bank=b,mutation=assign('request_sha256','0'*64))
        test('discover',q,bank=b,cap=15,mutation=assign('candidate_count',999))
        test('concept',read('concept'),bank=b,mutation=assign('target',0))
        test('decide',read('decide'),bank=b,mutation=assign('pattern',999))
        test('ranked',{'request':q,'minimum_report':raw(mi),'top':10},bank=b,mutation=assign('top',11))
        test('smallest-counterexample',{'request':q,'minimum_report':raw(mi),'formula':read('decide')['formula']},bank=b,mutation=assign('witness',{}))
        test('lean-bank',q,bank=b,mutation=assign('source','invalid Lean'))
        q2=read('crt-true');r2=run('crt',q2);self.assertEqual(r2['status'],'PROVED_PERIODIC_SEQUENT')
        test('lean-crt',[{**q2,'result':raw(r2)}],mutation=assign('source','invalid Lean'))
        test('lean-ideal',[{'request':read('ideal'),'report':raw(reports['ideal'])}],mutation=assign('source','invalid Lean'))
        cq={'features':['x','y','ok'],'target':'ok','rows':[[x,y,int(x+y>=0)] for x in range(-4,5) for y in range(-4,5)],'limit':2000}
        c=test('campaign',cq,mutation=assign('request_sha256','0'*64))
        test('box',read('box'),mutation=assign('box_sha256','0'*64))
        test('refine',{'request':cq,'base':raw(c),'max_parents':20,'max_new':100,'per_parent':5},mutation=assign('base_sha256','0'*64))
        i=next(i for i,l in enumerate(raw(c)['laws']) if l['target']==1 and len(l['guards'])==1 and raw(c)['atoms'][l['guards'][0]]==['ge',[[0,1],[1,1]],1,0])
        test('prove',{'request':cq,'campaign':raw(c),'domain':[],'target':[1,1,0],'law':i},mutation=assign('arithmetic_verified',False))
        test('prove-batch',{'request':cq,'campaign':raw(c),'domain':[],'target':[1,1,0],'limit':3},mutation=assign('eligible',999))
        test('gtc-dataset',read('gtc-dataset'),mutation=assign('limit',1))
        t=read('campaign');t['limit']=500
        f=test('freeze',t,mutation=assign('training_sha256','0'*64))
        ch={**t,'rows':[[x,y,int(x*y%6==0)] for x in range(5,9) for y in range(-4,5)]}
        a=test('audit',{'training':t,'challenge':ch,'frozen':raw(f)},mutation=assign('frozen_sha256','0'*64))
        test('periodic',{'training':t,'challenge':ch,'frozen':raw(f),'audit':raw(a),'target':[['prod',0,1],'mod',6,0],'limit':20},mutation=assign('frozen_sha256','0'*64))
        self.assertEqual(seen,set(MODES),set(MODES)-seen)
        print('OPERATIONS_OK',len(rows),json.dumps(rows,ensure_ascii=False),flush=True)
    def test_bank_cross_kind_matrix(self):
        for kind,ex in [('divisibility','divisibility-small'),('modular','modular'),('linear','linear-small'),('affine','affine-small'),('weighted','weighted-small')]:
            q=read(ex);b=run(kind,q);self.assertTrue(verify(q,b)['verified'])
            for mode,req in [('discover',q),('basis',q),('decide',{'request':q,'formula':['implies',0,1]}),('concept',{'request':q,'target':1,'features':[0]})]:
                with self.subTest(kind=kind,mode=mode):
                    r=run(mode,req,bank=b,kind=kind,cap=5 if mode=='discover' else None)
                    self.assertTrue(verify(req,r,bank=b)['verified'],(kind,mode,r['status']))
            if kind in ('linear','affine','weighted'):
                req={'request':q,'top':3};r=run('ranked',req,bank=b,kind=kind);self.assertTrue(verify(req,r,bank=b)['verified'],(kind,r['status']))
        print('BANK_MATRIX_OK 23',flush=True)
if __name__=='__main__':unittest.main()
