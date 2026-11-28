"""Single registry for CLI, documentation and worker routing.

`scope` is an upper bound on the mathematical interpretation of an operation.
A report can be partial, vacuous, false, or unknown within that scope.
"""
from dataclasses import dataclass

@dataclass(frozen=True)
class Mode:
    engine: str
    scope: str
    description: str
    bank: str = 'none'  # none / required
    verifier: str = 'native'  # native / replay / export

MODES = {}
def add(name, engine, scope, description, bank='none', verifier='native'):
    if name in MODES:
        raise RuntimeError('duplicate mode')
    MODES[name] = Mode(engine, scope, description, bank, verifier)

for name, description in {
    'crt': 'Exact congruence implication, factored by CRT',
    'valuation': 'Universal monomial divisibility implication',
    'sharp': 'Optimal exponent of monomial divisibility',
    'divisibility': 'Boolean monomial divisibility bank',
    'modular': 'Polynomial congruence bank with fixed moduli',
    'linear': 'Linear-form divisibility bank',
    'affine': 'Affine-form divisibility bank',
    'weighted': 'Affine-form divisibility with powers of the modulus',
    'ideal': 'Bounded polynomial identity proof and counterexample search',
    'pipeline': 'End-to-end discovery, decisions and certificate replay',
    'prime': 'Primality certificate',
}.items():
    add(name, 'M281', 'literal_arithmetic', description)
for name, description in {
    'observe': 'Opposite-truth collisions among finite records',
    'threshold': 'Obstructions to polynomial threshold separation on given data',
    'alternation': 'Alternating observations along a line',
}.items():
    add(name, 'M281', 'finite_records', description)
for name, description in {
    'rooted-hunt': 'Search for a root-zero collision between subdivided double stars',
    'rooted-factor': 'Root-zero classification using certified factorization',
    'rooted-bank': 'Counterexample to a fixed residue bank for root-zero double stars',
    'hybrid': 'Root-zero counterexample to a fixed hybrid observation bank',
    'hybrid-padic': 'Root-zero counterexample including fixed p-adic observations',
}.items():
    add(name, 'M281', 'restricted_root_zero_double_stars_not_GTC', description)
add('asymptotic', 'M281', 'literal_affine_rays', 'Eventual observation equality on affine rays')
for name, desc in {
    'ranked': 'Rank certified refutations by minimum modulus',
    'gaps': 'Find prime-power vs composite modulus gaps',
    'minimum-modulus': 'Find minimum modulus per truth pattern',
    'basis': 'Synthesize an irredundant logical basis',
    'concept': 'Synthesize a concept or refute the observable vocabulary',
    'discover': 'Classify candidate implications over a complete bank',
    'decide': 'Decide a Boolean expression over a complete bank',
    'smallest-counterexample': 'Find the smallest modulus refuting a Boolean expression',
}.items():
    add(name, 'M281', 'literal_certified_bank', desc, 'required')
for name, bank, desc in (
    ('lean-bank','required','Export a verified valuation-bank Lean source'),
    ('lean-crt','none','Export verified modular sequents as Lean source'),
    ('lean-ideal','none','Export polynomial identity Lean source')):
    add(name, 'M281', 'generated_lean_source_not_kernel_checked', desc, bank, 'export')
for name, scope, desc, v in (
    ('campaign','finite_records','Generate and classify finite-record conjectures','native'),
    ('box','finite_integer_box','Enumerate an explicit finite integer domain','native'),
    ('refine','finite_records','Refine a finite campaign using its original report','native'),
    ('prove','literal_linear_sequent','Prove a selected literal linear implication','native'),
    ('prove-batch','literal_linear_sequent','Attempt a bounded batch of linear proofs','native'),
    ('gtc-dataset','restricted_root_zero_double_stars_not_GTC','Generate root-zero double-star records','replay')):
    add(name, 'M279', scope, desc, verifier=v)
for name, scope, desc, v in (
    ('freeze','finite_records','Freeze a training-only conjecture campaign','replay'),
    ('audit','finite_records','Audit a frozen campaign on disjoint challenge rows','native'),
    ('periodic','literal_modular_sequents','Certify surviving literal modular implications','native')):
    add(name, 'M280', scope, desc, verifier=v)

BANK_KINDS = ('divisibility', 'modular', 'linear', 'affine', 'weighted')
DIV_ONLY = {'gaps','minimum-modulus','smallest-counterexample','lean-bank'}
