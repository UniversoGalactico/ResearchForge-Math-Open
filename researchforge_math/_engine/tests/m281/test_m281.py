import copy,json,itertools,math,random,unittest
from tools_m281 import crt,valuation as V,boolean_divisibility as B,prime_layers as L,polynomial_modular as P,observation as O,threshold as T,rooted as R,rooted_universal as U,hybrid as H,hybrid_padic as HP,asymptotic as A,primecert as PC,concepts as C
from tools_m279 import gtc
import rf_m280_periodic as OLD
import rf_m280 as M

def wire(x):return json.loads(json.dumps(x))
def atom(k,i,j,m,r=0):return [[k,i,j],'mod',m,r]
def pa(m,e,c=1,r=0):return {'modulus':m,'residue':r,'terms':[[c,e]]}

class CRT(unittest.TestCase):
    def test_differential(self):
        rng=random.Random(281);n=0
        for _ in range(1000):
            def a():
                k=rng.choice(['x','sum','diff','prod']);i=rng.randrange(2);j=i if k=='x' else rng.randrange(i,2);m=rng.choice([2,3,4,5,6,8,9,10,12]);return atom(k,i,j,m,rng.randrange(m))
            gs=[a() for _ in range(rng.randrange(4))];t=a();y=rng.randrange(2)
            old=OLD.check(gs,t,y,1000000);r=crt.check(gs,t,y,100000)
            self.assertEqual(old['status'],r['status'],(gs,t,y));self.assertTrue(crt.verify(gs,t,y,wire(r)));n+=1
        self.assertEqual(n,1000)
    def test_vacuous_and_budget(self):
        x=atom('x',0,0,2);g=[x,atom('x',0,0,2,1)];t=atom('prod',0,1,6)
        self.assertEqual(crt.check(g,t,1)['status'],'PROVED_VACUOUS_SEQUENT')
        q=crt.check([atom('x',0,0,100000000,1)],t,1,1);self.assertEqual(q['status'],'UNKNOWN_BUDGET');self.assertFalse(crt.verify([atom('x',0,0,100000000,1)],t,1,q))
        self.assertEqual(list(crt.grid([])),[()]);self.assertEqual(list(itertools.islice(crt.grid([10**20,10**20]),2)),[(0,0),(0,1)])
    def test_mutation(self):
        gs=[atom('x',0,0,2)];t=atom('prod',0,1,6);r=crt.check(gs,t,1);self.assertTrue(crt.verify(gs,t,1,r));r['witness']['1']=3;self.assertFalse(crt.verify(gs,t,1,r))
        p=crt.check([atom('x',0,0,6)],t,1);p['premise_witness']['0']=1;self.assertFalse(crt.verify([atom('x',0,0,6)],t,1,p))
    def test_minimal(self):
        gs=[atom('x',0,0,2),atom('x',0,0,6),atom('x',1,1,3)];t=atom('prod',0,1,6);r=crt.minimize(gs,t,1);self.assertEqual(r['status'],'DELETION_MINIMAL');self.assertTrue(crt.verify(r['guards'],t,1,r['result']))

class Valuation(unittest.TestCase):
    def test_sharp(self):
        q={'variables':2,'premises':[[3,0,5],[0,4,7]],'product':[2,3]};r=V.optimize(q);self.assertEqual(r['optimal_rational'],[103,12]);self.assertEqual(r['integer_exponent'],8);self.assertTrue(V.opt_verify(q,wire(r)));r['integer_exponent']=9;self.assertFalse(V.opt_verify(q,r))
    def test_cases(self):
        q={'variables':2,'premises':[[3,0,5],[0,4,7]],'goal':[2,3,8]};r=V.solve(q);self.assertTrue(V.verify(q,r));self.assertEqual(r['status'],'PROVED_ALL_MODULI');q['goal'][-1]=9;r=V.solve(q);self.assertTrue(V.verify(q,r));self.assertEqual(r['status'],'REFUTED_UNIVERSAL_DIVISIBILITY')
        q['premises'].append([0,0,1]);r=V.solve(q);self.assertEqual(r['status'],'PROVED_VACUOUS_DIVISIBILITY');self.assertTrue(V.verify(q,r));r['status']='PROVED_ALL_MODULI';self.assertFalse(V.verify(q,r))
    def test_random_sharp_independent(self):
        rng=random.Random(5)
        for _ in range(30):
            a,b,u,v,s,t=[rng.randrange(1,10) for _ in range(6)]
            q={'variables':2,'premises':[[a,0,u],[0,b,v]],'product':[s,t]};r=V.optimize(q);self.assertTrue(V.opt_verify(q,r));from fractions import Fraction
            self.assertEqual(Fraction(*r['optimal_rational']),Fraction(s*u,a)+Fraction(t*v,b))

class Boolean(unittest.TestCase):
    def setUp(self):
        self.q={'variables':2,'atoms':[[1,0,1],[0,1,1],[1,1,1],[2,0,1],[0,2,1]]};self.r=B.solve(self.q);self.assertTrue(B.verify(self.q,wire(self.r)))
    def test_full_minimum(self):
        q,r=self.q,self.r;m=L.solve(q,r);self.assertTrue(L.verify(q,r,wire(m)));self.assertEqual(set(x['pattern'] for x in m['minima']),set(r['global_patterns']))
        f=['implies',2,['or',0,1]];w=L.smallest_counterexample(q,r,m,f);self.assertEqual(w['witness']['modulus'],4);self.assertTrue(B.verify_witness(q,w['witness']))
        # Independent original integer enumeration (includes zero and negatives).
        for x in m['minima']:
            n=x['modulus'];
            if n>80:continue
            found=None
            for z in range(2,n+1):
                if any(sum(1<<i for i,a in enumerate(q['atoms']) if math.prod(v**e for v,e in zip(row,a[:-1]))%z**a[-1]==0)==x['pattern'] for row in itertools.product(range(z**max(a[-1] for a in q['atoms'])),repeat=2)):
                    found=z;break
            self.assertEqual(found,n)
    def test_mutation(self):
        r=copy.deepcopy(self.r);r['entries'][0]['certificate'][0]+=100;self.assertFalse(B.verify(self.q,r));r=copy.deepcopy(self.r);r['entries'].pop();self.assertFalse(B.verify(self.q,r));r=copy.deepcopy(self.r);r['global_patterns'].pop();self.assertFalse(B.verify(self.q,r))
    def test_partial(self):
        r=B.solve(self.q,max_nodes=1);self.assertEqual(r['status'],'PARTIAL');self.assertTrue(B.verify(self.q,r,False));self.assertFalse(B.verify(self.q,r));self.assertEqual(B.decide(self.q,r,True)['status'],'UNKNOWN_INCOMPLETE_BANK')
    def test_gaps_and_basis(self):
        g=L.gap_discovery(self.q,self.r);self.assertTrue(L.verify_gaps(self.q,self.r,wire(g)));z=C.basis('divisibility',self.q,self.r);self.assertTrue(C.verify_basis('divisibility',self.q,self.r,wire(z)));z['prime_clauses'].pop();self.assertFalse(C.verify_basis('divisibility',self.q,self.r,z))
    def test_random_banks(self):
        rng=random.Random(43)
        for _ in range(25):
            q={'variables':2,'atoms':[[rng.randrange(4),rng.randrange(4),rng.randrange(1,4)] for i in range(5)]};r=B.solve(q);self.assertTrue(B.verify(q,r));allowed=set(r['global_patterns']);local=set(r['local_patterns'])
            for t in range(1,4):self.assertTrue(set(dict(L.fixed(q,t)['patterns']))<=local)
            for z in range(2,12):
                for x,y in itertools.product(range(-4,5),repeat=2):
                    mask=sum(1<<j for j,(a,b,c) in enumerate(q['atoms']) if x**a*y**b%z**c==0);self.assertIn(mask,allowed)
            for m in allowed:self.assertTrue(B.verify_witness(q,B.pattern_witness(q,r,m)))

class Modular(unittest.TestCase):
    def test_differential(self):
        rng=random.Random(15)
        for _ in range(120):
            q={'variables':2,'atoms':[]}
            for i in range(4):
                m=rng.choice([2,3,4,5,6]);q['atoms'].append({'modulus':m,'residue':rng.randrange(m),'terms':[[rng.randrange(-3,4),[rng.randrange(3),rng.randrange(3)]] for j in range(rng.randrange(4))]})
            r=P.solve(q);self.assertTrue(P.verify(q,wire(r)));M=math.lcm(*(a['modulus'] for a in q['atoms']));expected=set()
            for row in itertools.product(range(M),repeat=2):
                expected.add(sum(1<<i for i,a in enumerate(q['atoms']) if sum(c*math.prod(v**e for v,e in zip(row,es)) for c,es in a['terms'])%a['modulus']==a['residue']))
            self.assertEqual(expected,set(r['global_patterns']))
            for m in expected:self.assertTrue(P.verify_witness(q,m,P.witness(q,r,m)))
    def test_large_valuation(self):
        q={'variables':2,'atoms':[pa(2**25,[2,0]),pa(3**15,[0,3]),pa(2**24,[2,1]),pa(3**14,[1,1])]};r=P.solve(q);self.assertTrue(P.verify(q,r));self.assertLess(r['examined'],1000)
        z=copy.deepcopy(r);z['global_patterns'].pop();self.assertFalse(P.verify(q,z))
    def test_concept_dnf(self):
        q={'variables':2,'atoms':[pa(2,[1,0]),pa(2,[0,1]),pa(3,[1,0]),pa(3,[0,1]),pa(6,[1,1])]};r=P.solve(q);z=C.synthesize('modular',q,r,4,[0,1,2,3]);self.assertEqual(z['status'],'OPTIMAL_DNF');self.assertEqual(len(z['terms']),4);self.assertEqual(z['literal_count'],8);self.assertTrue(C.verify_concept('modular',q,r,wire(z)));z['terms'].pop();self.assertFalse(C.verify_concept('modular',q,r,z))
        z=C.synthesize('modular',q,r,4,[0,1,2]);self.assertEqual(z['status'],'REFUTED_OBSERVABLE_VOCABULARY');self.assertTrue(C.verify_concept('modular',q,r,z))
    def test_constants_and_zero(self):
        q={'variables':1,'atoms':[pa(8,[0],0),pa(8,[0],2),pa(8,[0],1,1),pa(8,[1],1,7)]};r=P.solve(q);self.assertTrue(P.verify(q,r));self.assertEqual(r['global_patterns'],[5,13])

class Structural(unittest.TestCase):
    def test_observation_random(self):
        rng=random.Random(12)
        for _ in range(50):
            q={'features':['a','b','c','d','t'],'target':'t','rows':[[rng.randrange(3) for _ in range(4)]+[rng.randrange(2)] for _ in range(20)]};r=O.solve(q);self.assertTrue(O.verify(q,r));bad=[]
            for m in range(16):
                if any(a[-1]!=b[-1] and all(a[j]==b[j] for j in range(4) if m>>j&1) for a,b in itertools.combinations(q['rows'],2)):bad.append(m)
            self.assertEqual(r['refuted_feature_subsets'],len(bad))
    def test_threshold(self):
        rows=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]];q={'rows':rows,'degree':1};r=T.solve(q);self.assertEqual(r['status'],'REFUTED_POLYNOMIAL_THRESHOLD_CLASS');self.assertTrue(T.verify(q,r));r['weights'][0][1][0]+=1;self.assertFalse(T.verify(q,r));q['degree']=2;r=T.solve(q);self.assertEqual(r['status'],'FINITE_SEPARATOR');self.assertTrue(T.verify(q,r))
    def test_line(self):
        q={'origin':[0,10],'direction':[1,-1],'records':[[i,i%2] for i in range(9)]};r=T.line_solve(q);self.assertTrue(T.line_verify(q,r));self.assertEqual(r['minimum_degree'],8)
    def test_rooted_small(self):
        for m in range(4,85):
            p=set(R.possible(m));self.assertEqual(p,set(gtc.possible_counts(m)))
            for a in range(1,(m-2)//2+1):
                b=m-2-a;self.assertEqual(a in p or b in p,U.decide(a,b))
                if m<13:self.assertEqual(a in p or b in p,gtc.brute(a,b))
    def test_rooted_collision(self):
        r=R.hunt(424,438);self.assertEqual(r['good'],[1,435]);self.assertEqual(r['bad'],[211,225]);self.assertTrue(R.verify_hunt(r));r['label']['hub_x']=0;self.assertFalse(R.verify_hunt(r))
    def test_hybrid(self):
        q={'moduli':[2,3,5,7],'polynomials':[[[6,1,0],[-1,0,1]],[[1,2,0],[-1,0,1]]]};r=H.solve(q);self.assertTrue(H.verify(q,wire(r)));r['p_certificate']['nodes'][str(r['p'])]['witness']=1;self.assertFalse(H.verify(q,r))
    def test_padic_hybrid(self):
        q={'moduli':[2,3,5],'polynomials':[[[1,1,0],[-1,0,1]]], 'valuations':[{'prime':2,'polynomial':[[1,0,1],[-2,0,0]]},{'prime':3,'polynomial':[[1,0,1],[-2,0,0]]},{'prime':5,'polynomial':[]}]};r=HP.solve(q);self.assertTrue(HP.verify(q,wire(r)));r['observations']['valuations'][0]+=1;self.assertFalse(HP.verify(q,r))
    def test_asymptotic(self):
        q={'variables':2,'rays':[{'slope':[2,3],'offset':[1,4]},{'slope':[3,3],'offset':[0,4]}],'polynomials':[[[5,[1,0]],[-4,[0,1]]]],'moduli':[2,3]};r=A.solve(q);self.assertTrue(A.verify(q,r));self.assertEqual(r['status'],'EVENTUAL_SIGN_DISTINCTION')
        q['polynomials']=[[[1,[2,0]],[-1,[0,1]]]];r=A.solve(q);self.assertEqual(r['status'],'EVENTUAL_COLLISION_PROGRESSION');self.assertTrue(A.verify(q,r));r['polynomial_certificates'][0][0]['coefficients'][0]+=1;self.assertFalse(A.verify(q,r))
    def test_prime(self):
        for n in [2,3,7,97,65537,100003,9334640687996463841]:
            r=PC.prove(n);self.assertTrue(PC.verify(n,r));
        for n in [4,9,15,341,561,1105,1729,3215031751]:self.assertIsNone(PC.prove(n))

if __name__=='__main__':unittest.main()
