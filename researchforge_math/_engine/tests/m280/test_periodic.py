import unittest
import rf_m280_periodic as P
class PeriodicTests(unittest.TestCase):
    def test_true_false_vacuous(self):
        x=('x',0,0);y=('x',1,1);p=('prod',0,1)
        self.assertEqual(P.check([(x,'mod',2,0),(y,'mod',3,0)],(p,'mod',6,0),1)['status'],'PROVED_PERIODIC_SEQUENT')
        r=P.check([(x,'mod',2,0)],(p,'mod',6,0),1)
        self.assertEqual(r['status'],'REFUTED_INTEGER_SEQUENT');self.assertEqual(r['witness'],{'0':2,'1':1})
        self.assertEqual(P.check([(x,'mod',2,0),(x,'mod',2,1)],(p,'mod',6,0),1)['status'],'PROVED_VACUOUS_SEQUENT')
    def test_unknown_and_unsupported(self):
        x=('x',0,0);p=('prod',0,1)
        self.assertEqual(P.check([(x,'mod',97,0)],(p,'mod',6,0),1,100)['status'],'UNKNOWN_BUDGET')
        self.assertEqual(P.check([(x,'lo',2,0)],(p,'mod',6,0),1)['status'],'UNSUPPORTED')
        self.assertEqual(P.check([(('gcd',0,1),'mod',2,0)],(p,'mod',6,0),1)['status'],'UNSUPPORTED')
