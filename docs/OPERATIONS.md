# Operation index

All operations use `python -B -m researchforge_math run MODE INPUT.json`. Use `--output` to save a new file and `verify INPUT.json REPORT.json` to replay. Bank-dependent modes additionally require `--bank BANK.json`; choose `--kind` when the bank is not monomial divisibility.

| Mode | Engine | Scope | Bank | Method | Description |
|---|---|---|---|---|---|
| `affine` | M281 | `literal_arithmetic` | none | native | Affine-form divisibility bank |
| `alternation` | M281 | `finite_records` | none | native | Alternating observations along a line |
| `asymptotic` | M281 | `literal_affine_rays` | none | native | Eventual observation equality on affine rays |
| `audit` | M280 | `finite_records` | none | native | Audit a frozen campaign on disjoint challenge rows |
| `basis` | M281 | `literal_certified_bank` | required | native | Synthesize an irredundant logical basis |
| `box` | M279 | `finite_integer_box` | none | native | Enumerate an explicit finite integer domain |
| `campaign` | M279 | `finite_records` | none | native | Generate and classify finite-record conjectures |
| `concept` | M281 | `literal_certified_bank` | required | native | Synthesize a concept or refute the observable vocabulary |
| `crt` | M281 | `literal_arithmetic` | none | native | Exact congruence implication, factored by CRT |
| `decide` | M281 | `literal_certified_bank` | required | native | Decide a Boolean expression over a complete bank |
| `discover` | M281 | `literal_certified_bank` | required | native | Classify candidate implications over a complete bank |
| `divisibility` | M281 | `literal_arithmetic` | none | native | Boolean monomial divisibility bank |
| `freeze` | M280 | `finite_records` | none | replay | Freeze a training-only conjecture campaign |
| `gaps` | M281 | `literal_certified_bank` | required | native | Find prime-power vs composite modulus gaps |
| `gtc-dataset` | M279 | `restricted_root_zero_double_stars_not_GTC` | none | replay | Generate root-zero double-star records |
| `hybrid` | M281 | `restricted_root_zero_double_stars_not_GTC` | none | native | Root-zero counterexample to a fixed hybrid observation bank |
| `hybrid-padic` | M281 | `restricted_root_zero_double_stars_not_GTC` | none | native | Root-zero counterexample including fixed p-adic observations |
| `ideal` | M281 | `literal_arithmetic` | none | native | Bounded polynomial identity proof and counterexample search |
| `lean-bank` | M281 | `generated_lean_source_not_kernel_checked` | required | export | Export a verified valuation-bank Lean source |
| `lean-crt` | M281 | `generated_lean_source_not_kernel_checked` | none | export | Export verified modular sequents as Lean source |
| `lean-ideal` | M281 | `generated_lean_source_not_kernel_checked` | none | export | Export polynomial identity Lean source |
| `linear` | M281 | `literal_arithmetic` | none | native | Linear-form divisibility bank |
| `minimum-modulus` | M281 | `literal_certified_bank` | required | native | Find minimum modulus per truth pattern |
| `modular` | M281 | `literal_arithmetic` | none | native | Polynomial congruence bank with fixed moduli |
| `observe` | M281 | `finite_records` | none | native | Opposite-truth collisions among finite records |
| `periodic` | M280 | `literal_modular_sequents` | none | native | Certify surviving literal modular implications |
| `pipeline` | M281 | `literal_arithmetic` | none | native | End-to-end discovery, decisions and certificate replay |
| `prime` | M281 | `literal_arithmetic` | none | native | Primality certificate |
| `prove` | M279 | `literal_linear_sequent` | none | native | Prove a selected literal linear implication |
| `prove-batch` | M279 | `literal_linear_sequent` | none | native | Attempt a bounded batch of linear proofs |
| `ranked` | M281 | `literal_certified_bank` | required | native | Rank certified refutations by minimum modulus |
| `refine` | M279 | `finite_records` | none | native | Refine a finite campaign using its original report |
| `rooted-bank` | M281 | `restricted_root_zero_double_stars_not_GTC` | none | native | Counterexample to a fixed residue bank for root-zero double stars |
| `rooted-factor` | M281 | `restricted_root_zero_double_stars_not_GTC` | none | native | Root-zero classification using certified factorization |
| `rooted-hunt` | M281 | `restricted_root_zero_double_stars_not_GTC` | none | native | Search for a root-zero collision between subdivided double stars |
| `sharp` | M281 | `literal_arithmetic` | none | native | Optimal exponent of monomial divisibility |
| `smallest-counterexample` | M281 | `literal_certified_bank` | required | native | Find the smallest modulus refuting a Boolean expression |
| `threshold` | M281 | `finite_records` | none | native | Obstructions to polynomial threshold separation on given data |
| `valuation` | M281 | `literal_arithmetic` | none | native | Universal monomial divisibility implication |
| `weighted` | M281 | `literal_arithmetic` | none | native | Affine-form divisibility with powers of the modulus |

## Examples

- `example demo`, then `run pipeline`: small complete demonstration.
- `example divisibility-small`, then `run divisibility`: build a bank; `example decide`, then `run decide ... --bank BANK.json`: ask a Boolean question.
- `example crt-false` / `crt-true`: a refuted/proved literal modular implication.
- `example campaign`, `run freeze`: produce finite conjecture evidence; `audit` requires a disjoint challenge and the raw frozen certificate.
- `example boolean_bank`, `linear_bank`, `affine_bank`, `weighted_bank`: larger benchmarks, with optional budgets.
- `example rooted-factor`, `rooted-hunt`, `rooted-bank`, `hybrid_large`, `hybrid_padic`: restricted root-zero problems, not GTC.

The M279–M281 source documentation and fixtures remain under `_engine/` for exact reference. `native` means the historical certificate verifier is used; `replay` means a result is independently regenerated or reconstructed according to the adapter; `export` means text generation is replayed, not Lean kernel checking. No mode implicitly understands natural-language mathematics.
