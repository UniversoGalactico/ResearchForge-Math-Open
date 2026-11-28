import unittest,random,itertools,copy,json,math
from tools_m281 import affine_divisibility as A,weighted_divisibility as W,linear_divisibility as L,concepts as C

def wire(x):return json.loads(json.dumps(x))
class AffineWeighted(unittest.TestCase):
    def test_affine_random_exact(self):
        rng=random.Random(192)
        for _ in range(80):
            d=rng.randrange(1,4);k=rng.randrange(2,6);q={'variables':d,'forms':[[rng.randrange(-4,5) for j in range(d+1)] for i in range(k)]};r=A.solve(q);self.assertTrue(A.verify(q,wire(r)));ds,mins=A.recover(q,r);observed={}
            for m in range(2,11):
                c=[0]*(1<<k)
                for x in itertools.product(range(m),repeat=d):c[A.pattern(q,m,list(x))]+=1
                self.assertEqual(c,A.exact_counts(ds,d,k,m))
                for p,n in enumerate(c):
                    if n:observed.setdefault(p,m)
            self.assertEqual(observed,{a['pattern']:a['modulus'] for a in mins if a['modulus']<=10})
            for a in mins:
                m,p=a['modulus'],a['pattern'];self.assertGreater(A.exact_counts(ds,d,k,m)[p],0);x=A.sample(q,r,p,m);self.assertIsNotNone(x);self.assertEqual(A.pattern(q,m,x),p)
    def test_affine_exceptional_zero_rows(self):
        q={'variables':1,'forms':[[1,0],[1,-6],[0,1],[0,0]]};r=A.solve(q);self.assertTrue(A.verify(q,r));z=A.decide(q,r,['not',['and',0,1]]);self.assertEqual(z['minimum_modulus'],2);self.assertEqual(z['exact_count_at_modulus'],1);self.assertEqual(r['exceptional_primes'],[[2,2],[3,2]])
        self.assertEqual(A.decide(q,r,3)['status'],'PROVED_UNIVERSAL_AFFINE_DIVISIBILITY');self.assertEqual(A.decide(q,r,['not',2])['status'],'PROVED_UNIVERSAL_AFFINE_DIVISIBILITY')
    def test_weighted_random(self):
        rng=random.Random(918)
        for _ in range(100):
            d=rng.randrange(1,3);k=rng.randrange(2,6);q={'variables':d,'atoms':[{'form':[rng.randrange(-4,5) for j in range(d+1)],'power':rng.randrange(1,3)} for i in range(k)]};r=W.solve(q);self.assertTrue(W.verify(q,wire(r)));ds,mins=W.recover(q,r);E=r['max_power'];observed={}
            for m in range(2,7):
                c=[0]*(1<<k)
                for x in itertools.product(range(m**E),repeat=d):c[W.pattern(q,m,list(x))]+=1
                self.assertEqual(c,W.exact_counts(ds,E*d,k,m))
                for p,n in enumerate(c):
                    if n:observed.setdefault(p,m)
            self.assertEqual(observed,{a['pattern']:a['modulus'] for a in mins if a['modulus']<=6})
            for a in mins:
                m,p=a['modulus'],a['pattern'];self.assertGreater(W.exact_counts(ds,E*d,k,m)[p],0);x=W.sample(q,p,m);self.assertIsNotNone(x);self.assertEqual(W.pattern(q,m,x),p)
    def test_weighted_power_one_matches_affine(self):
        rng=random.Random(7)
        for _ in range(30):
            d=rng.randrange(1,4);k=rng.randrange(2,6);q={'variables':d,'forms':[[rng.randrange(-5,6) for j in range(d+1)] for i in range(k)]};a=A.solve(q);wq={'variables':d,'atoms':[{'form':f,'power':1} for f in q['forms']]};w=W.solve(wq);self.assertTrue(W.verify(wq,w));self.assertEqual([(x['pattern'],x['modulus']) for x in a['minima']],[(x['pattern'],x['modulus']) for x in w['minima']]);ds,_=W.recover(wq,w);dd,_=A.recover(q,a)
            for m in [2,3,4,6,12,97]:self.assertEqual(W.exact_counts(ds,d,k,m),A.exact_counts(dd,d,k,m))
    def test_weighted_large_power_exact(self):
        q={'variables':1,'atoms':[{'form':[1,0],'power':8},{'form':[2,0],'power':8},{'form':[1,0],'power':7},{'form':[0,64],'power':2}]};r=W.solve(q);self.assertTrue(W.verify(q,r));z=W.decide(q,r,['implies',1,0]);self.assertEqual(z['minimum_modulus'],2);self.assertEqual(W.pattern(q,2,z['witness']),z['pattern']);self.assertEqual(W.decide(q,r,['implies',1,2])['status'],'PROVED_UNIVERSAL_WEIGHTED_DIVISIBILITY')
    def test_mutation_and_concepts(self):
        q={'variables':1,'atoms':[{'form':[1,0],'power':1},{'form':[1,0],'power':2},{'form':[1,1],'power':1}]};r=W.solve(q);b=C.basis('weighted',q,r);self.assertTrue(C.verify_basis('weighted',q,r,wire(b)));z=copy.deepcopy(r);z['smith'][1]['Aug']['diag']=[2];self.assertFalse(W.verify(q,z));z=copy.deepcopy(r);z['minima'][0]['factors'][0][1]+=1;self.assertFalse(W.verify(q,z));z=W.solve(q,op_cap=1);self.assertEqual(z['status'],'UNKNOWN_BUDGET');self.assertFalse(W.verify(q,z))
if __name__=='__main__':unittest.main()
