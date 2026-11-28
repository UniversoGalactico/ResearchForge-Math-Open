import unittest,copy,json
from pathlib import Path
from tools_m281 import rooted_factor as R,ideal_divisibility as I,pipeline as X
from tools_m279 import gtc
EX=Path(__file__).resolve().parents[2]/'examples/m281'
class Integration(unittest.TestCase):
    def test_rooted_exact_small(self):
        for a in range(1,11):
            for b in range(a,11):
                q={'a':a,'b':b};r=R.solve(q);self.assertTrue(R.verify(q,r));p=gtc.possible_counts(a+b+2)
                self.assertEqual(r['status']=='ROOT_ZERO_EXISTS',a in p or b in p)
                bad=copy.deepcopy(r);bad['divisor_count']+=1;self.assertFalse(R.verify(q,bad))
    def test_large_factor_and_mutation(self):
        q=json.loads((EX/'rooted_compact.json').read_text())[0];r=R.solve(q,seconds=10);self.assertTrue(R.verify(q,r));bad=copy.deepcopy(r);bad['factorization'][0]['exponent']+=1;self.assertFalse(R.verify(q,bad))
    def test_pipeline(self):
        q=json.loads((EX/'pipeline.json').read_text());q['options'].update(max_laws=10,top=5,ranked=False,basis=False)
        r=X.run(q);self.assertTrue(X.verify(q,r));r['summary']['candidate_count']+=1;self.assertFalse(X.verify(q,r))
    def test_ideal_fixtures(self):
        for q in json.loads((EX/'ideal.json').read_text()):
            r=I.solve(q);self.assertTrue(I.verify(q,r));bad=copy.deepcopy(r);bad['request_sha256']='0'*64;self.assertFalse(I.verify(q,bad))
