import copy, itertools, json, unittest
from tools_m279 import campaign as C,box,gtc,proof,refine

class Campaign(unittest.TestCase):
    def setUp(self):
        self.q={'features':['x','y','ok'],'target':'ok','rows':[[x,y,int(x+y>=0)] for x in range(-4,5) for y in range(-4,5)],'limit':2000}
    def test_replay(self):
        r=C.run(self.q);self.assertTrue(C.verify(self.q,json.loads(json.dumps(r))));self.assertEqual(sum(r['summary']['counts'].values()),2000)
    def test_tampering(self):
        r=C.run(self.q)
        for key,value in [('target',7),('support',999),('counterexample',999),('status','PROVED')]:
            z=copy.deepcopy(r);z['laws'][0][key]=value;self.assertFalse(C.verify(self.q,z))
    def test_missing_law(self):
        r=C.run(self.q);r['laws'].pop();self.assertFalse(C.verify(self.q,r))
    def test_wrong_request(self):
        r=C.run(self.q);q=copy.deepcopy(self.q);q['rows'][0][-1]^=1;self.assertFalse(C.verify(q,r))
    def test_noninteger(self):
        q=copy.deepcopy(self.q);q['rows'][0][0]=True
        with self.assertRaises(ValueError):C.run(q)
    def test_pair_unique(self):
        for n in range(1,18):
            import random
            laws=list(C.candidate_bank(n,10000,random.Random(19)))
            self.assertEqual(len(laws),len(set(laws)));self.assertEqual(len(laws),n*(n+1))
    def test_vacuity(self):
        r=C.run({'features':['x','ok'],'target':'ok','rows':[[0,1]],'limit':2000,'thresholds':[1],'moduli':[]});self.assertEqual(r['summary']['counts'],{'VACUOUS_ON_CORPUS':6})
    def test_proof(self):
        r=C.run(self.q)
        i=next(i for i,l in enumerate(r['laws']) if l['target']==1 and len(l['guards'])==1 and r['atoms'][l['guards'][0]]==('ge',((0,1),(1,1)),1,0))
        z=proof.run(self.q,r,i,[],[1,1,0]);self.assertTrue(z['arithmetic_verified']);self.assertEqual(z['result']['status'],'PROVED');self.assertFalse(z['lean_checked'])
        with self.assertRaises(ValueError):proof.run(self.q,r,i,[],[1,-1,0])
    def test_refine(self):
        r=C.run(self.q);z=refine.run(self.q,r,20,100,5);self.assertTrue(refine.verify(self.q,r,z));self.assertTrue(z['laws'])
        z['laws'][0]['status']='PROVED';self.assertFalse(refine.verify(self.q,r,z))
    def test_box(self):
        q={'variables':{'x':[-3,3],'y':[-2,2]},'derived':{'sum':['add','x','y']},'property':['ge','sum',0],'where':['ge','x',0],'campaign':{'limit':500}}
        r=box.run(q);self.assertEqual(r['campaign']['summary']['unique_rows'],20);self.assertTrue(box.verify(q,r));q['variables']['x']=[-3,4];self.assertFalse(box.verify(q,r))
    def test_bad_ast(self):
        for x in [['eval','x'],['mod',1,0],['and',1,2],['eq',True,1],['abs',1,2]]:
            with self.assertRaises(ValueError):box.evaluate(x,{})
    def test_brute(self):
        for a in range(1,6):
            for b in range(a,6):
                p=gtc.possible_counts(a+b+2);self.assertEqual(a in p or b in p,gtc.brute(a,b),(a,b))
    def test_gtc_formula(self):
        q=gtc.dataset(32,10)
        for a,b,m,*rest,root in q['rows']:
            expected=any(m%d==0 and any(0<=c-(m//d-2)<=d-1 and (d%2==0 or (c-(m//d-2))%2==0) for c in (a,b)) for d in range(1,m//2+1));self.assertEqual(bool(root),expected,(a,b))

if __name__=='__main__':unittest.main()
