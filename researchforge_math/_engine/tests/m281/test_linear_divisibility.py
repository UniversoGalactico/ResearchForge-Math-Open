import unittest,random,itertools,math,copy,json
from tools_m281 import linear_divisibility as L,concepts as C

def wire(x):return json.loads(json.dumps(x))

def determinant(a):
    n=len(a)
    if n==0:return 1
    if n==1:return a[0][0]
    return sum((-1)**j*a[0][j]*determinant([r[:j]+r[j+1:] for r in a[1:]]) for j in range(n))

def smith_minors(a,d):
    ds=[];last=1
    for r in range(1,min(len(a),d)+1):
        g=0
        for i in itertools.combinations(range(len(a)),r):
            for j in itertools.combinations(range(d),r):
                g=math.gcd(g,determinant([[a[u][v] for v in j] for u in i]))
                if g==last:break
            if g==last:break
        if not g:break
        ds.append(g//last);last=g
    return ds

class LinearTests(unittest.TestCase):
    def test_smith_independent_minors(self):
        rng=random.Random(281)
        for _ in range(1000):
            d=rng.randrange(1,6);n=rng.randrange(0,7);a=[[rng.randrange(-8,9) for _ in range(d)] for j in range(n)]
            c=L.smith(a,d);self.assertEqual(L.smith_verify(a,d,c),smith_minors(a,d),(a,c));
        c=L.smith([[2,0],[0,3]],2);self.assertEqual(c['diag'],[1,6]);c['diag']=[2,3]
        with self.assertRaises(ValueError):L.smith_verify([[2,0],[0,3]],2,c)
    def test_exact_counts_and_minima(self):
        rng=random.Random(17)
        for _ in range(80):
            d=rng.randrange(1,4);k=rng.randrange(2,6);q={'variables':d,'forms':[[rng.randrange(-3,4) for j in range(d)] for i in range(k)]};r=L.solve(q);self.assertTrue(L.verify(q,wire(r)));ds,mins=L.recover(q,r);observed={}
            # Check exact counts and every reported minimum modulus <= 12.
            for m in range(2,13):
                c=[0]*(1<<k)
                for x in itertools.product(range(m),repeat=d):c[L.pattern(q,m,list(x))]+=1
                self.assertEqual(c,L.exact_counts(ds,d,k,m))
                for p,n in enumerate(c):
                    if n:observed.setdefault(p,m)
            self.assertEqual(observed,{a['pattern']:a['modulus'] for a in mins if a['modulus']<=12})
            for a in mins:
                m,p=a['modulus'],a['pattern'];self.assertGreater(L.exact_counts(ds,d,k,m)[p],0)
                x=L.sample(q,r,p,m);self.assertIsNotNone(x);self.assertEqual(L.pattern(q,m,x),p)
    def test_finite_field_small_prime_trap(self):
        # A 2-D vector cannot avoid every 1-D subspace over F_2, but it can
        # over F_3. Hence all three nonzero forms false has minimal modulus 3.
        q={'variables':2,'forms':[[1,0],[0,1],[1,1]]};r=L.solve(q);self.assertTrue(L.verify(q,r));x=L.decide(q,r,['or',0,1,2]);self.assertEqual(x['minimum_modulus'],3);self.assertEqual(x['exact_count_at_modulus'],2)
    def test_exceptional_prime(self):
        q={'variables':2,'forms':[[2,0],[0,3],[1,0],[0,1]]};r=L.solve(q);self.assertTrue(L.verify(q,r));self.assertEqual(r['exceptional_primes'],[[2,1],[3,1]]);x=L.decide(q,r,['implies',['and',0,1],['or',2,3]]);self.assertEqual(x['minimum_modulus'],6);self.assertEqual(x['pattern'],3);self.assertEqual(x['exact_count_at_modulus'],2)
    def test_synthesis(self):
        q={'variables':2,'forms':[[1,0],[0,1],[1,1],[2,0]]};r=L.solve(q);b=C.basis('linear',q,r);self.assertTrue(C.verify_basis('linear',q,r,wire(b)));x=C.synthesize('linear',q,r,2,[0,1,3]);self.assertEqual(x['status'],'REFUTED_OBSERVABLE_VOCABULARY');self.assertTrue(C.verify_concept('linear',q,r,x))
    def test_budget_and_tampering(self):
        q={'variables':2,'forms':[[2,0],[0,3],[1,0],[0,1]]};r=L.solve(q,op_cap=1);self.assertEqual(r['status'],'UNKNOWN_BUDGET');self.assertFalse(L.verify(q,r));r=L.solve(q);r['minima'][0]['modulus']+=1;self.assertFalse(L.verify(q,r));r=L.solve(q);r['exceptional_primes'].pop();self.assertFalse(L.verify(q,r));r=L.solve(q);r['smith'][-1]['ops'][0]=['add','r',0,0,1];self.assertFalse(L.verify(q,r))

if __name__=='__main__':unittest.main()
