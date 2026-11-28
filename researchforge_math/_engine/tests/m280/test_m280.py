import copy
import random
import unittest
import rf_m280 as M
from tools_m279 import gtc

class M280Tests(unittest.TestCase):
    def test_normal_form(self):
        rng = random.Random(11); e = ('x',0,0)
        for _ in range(1500):
            gs=[]
            for _ in range(rng.randrange(1,7)):
                k=rng.choice(['lo','hi','mod']); v=rng.randrange(2,12) if k=='mod' else rng.randrange(-30,31)
                gs.append((e,k,v,rng.randrange(v) if k=='mod' else 0))
            c=M.canonical(gs)
            self.assertEqual(c,M.canonical(list(reversed(gs))))
            if c is not None: self.assertEqual(c,M.canonical(c))
            for x in range(-80,81):
                self.assertEqual(all(M.holds(g,(x,)) for g in gs), c is not None and all(M.holds(g,(x,)) for g in c))
    def test_crt_and_contradiction(self):
        e=('x',0,0)
        self.assertIsNone(M.canonical([(e,'mod',4,0),(e,'mod',6,1)]))
        self.assertEqual(M.canonical([(e,'mod',4,1),(e,'mod',6,3)]),((e,'mod',12,9),))
        self.assertIsNone(M.canonical([(e,'lo',1,0),(e,'hi',2,0),(e,'mod',3,0)]))
    def fixtures(self):
        q={'features':['x','y','target'],'target':'target','rows':[[x,y,int(x*y%3==0)] for x in range(-4,5) for y in range(-4,5)],'limit':3000}
        ch={**q,'rows':[[x,y,int(x*y%3==0)] for x in range(5,10) for y in range(-4,5)]}
        return q,ch
    def test_frozen_replay(self):
        q,ch=self.fixtures(); f=M.freeze(q); r=M.audit(q,ch,f)
        self.assertEqual(len(f['laws']),3000); self.assertTrue(M.verify(q,ch,f,r))
        self.assertEqual(sum(r['summary']['counts'].values()),len(f['laws']))
        self.assertEqual(r['summary']['universal_proofs'],0)
        altered=copy.deepcopy(r); altered['results'][0][1]+=1
        self.assertFalse(M.verify(q,ch,f,altered))
        altered=copy.deepcopy(f); altered['laws'][0]['target']^=1
        self.assertFalse(M.verify(q,ch,altered,M.audit(q,ch,altered)))
    def test_overlap_even_if_target_changed(self):
        q,ch=self.fixtures();f=M.freeze(q);r=q['rows'][0];ch['rows'].append([*r[:-1],1-r[-1]])
        with self.assertRaises(ValueError):M.audit(q,ch,f)
    def test_gtc_small_oracle(self):
        for a in range(1,5):
            for b in range(a,5):
                p=gtc.possible_counts(a+b+2)
                self.assertEqual(a in p or b in p,gtc.brute(a,b))
    def test_exact_big_int(self):
        n=10**100; r=(n,n+1); self.assertEqual(M.value(('prod',0,1),r),n*(n+1))
    def test_no_observational_collapse(self):
        q,ch=self.fixtures(); f=M.freeze(q)
        self.assertGreater(len(f['laws']),f['summary']['train_observed_signatures'])

if __name__=='__main__':unittest.main()
