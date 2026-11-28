# ResearchForge Math 3.74 — M280 frozen adversarial discovery

Additive CLI over 3.73; historical MCP and plugin versions unchanged. `rf_m280.py` uses exact integer feature records with an explicit Boolean target (M279 request format). Up to 200,000 candidates per run, 16 columns and 12,000 records per split, subject to memory budgets. Generic feature corpus only; no automatic extraction of arbitrary mathematical semantics or proof of GTC.

## Workflow

1. `python rf_m280.py freeze training.json --output frozen.json` — build grammar using training-only thresholds, exact integer x, sum, difference, product, square and gcd; modular and interval predicates. Canonicalize conjunctions of bounds and congruences on the same expression via generalized CRT. Reject proven contradictory premises. Generate diverse random conjunctions and repair training near-misses. Finite observational aliases are not treated as algebraically equivalent; repair search uses an explicit diversity heuristic, not exhaustive enumeration.
2. `python rf_m280.py audit training.json --challenge challenge.json --frozen frozen.json --output audit.json` — evaluate all frozen candidates on disjoint feature vectors. Challenge should be independently prepared or generated after freezing; software prevents exact feature-vector overlap, not human leakage or shared provenance. Reports include counterexample row indexes into sorted, deduplicated records. Audit reports remain untrusted until replay.
3. `python rf_m280.py verify training.json --challenge challenge.json --frozen frozen.json --report audit.json` — regenerate candidates and audit with scalar guard evaluations instead of cached expression values. Shared grammar, canonicalizer and oracle semantics are not independent formal verifications.
4. `python rf_m280_periodic.py batch training.json frozen.json audit.json target.json --output periodic.json` — given explicit modular target semantics, select surviving modular-only laws and check complete residue domains for literal polynomial sequents. `target.json` example: `[["prod",0,1],"mod",6,0]` means x0*x1 divisible by 6. No gcd or inequalities in the periodic proof bridge. `verify` in place of `batch` takes periodic report in place of target JSON and replays certificate calculations. First verify the finite campaign separately. Each universal certificate applies to the explicit integer sequent, not an unspecified original mathematical problem. No Lean claim.

Proof: integer polynomial expressions preserve congruence modulo every positive m. Let L be the lcm of every modulus in premise and conclusion. Each truth value is invariant under changing any participating variable by L. Checking every vector in [0,L)^d therefore checks all integer vectors, including negatives. If the budget is exceeded, return UNKNOWN. Vacuous sequents are marked separately. A violating residue vector is an exact integer counterexample. This is an elementary theorem, not a novel result.

## Reproduction

`python -m unittest discover -s tests/m280 -v` (9 tests). Historical M279: `python -m unittest discover -s tests/m279 -v` (13 tests).

Run `PYTHONPATH=. python run_campaigns_m280.py /path/to/evidence` for 100,000 rooted subdivided-double-star candidates and 50,000 product-divisibility candidates. The GTRE adapter is M279's classification; small cases cross-checked by direct label enumeration. No GTC theorem.

Evidence counts: 150,000 canonical-distinct candidates (not logically independent); 75,376 refuted on records, 18,497 finite survivors, 54,146 no cross support, 1,981 insufficient support. 2,113 generated contradictory premises and 868 canonical duplicates rejected before the budget. 979 periodic candidates eligible and attempted: 853 proved nonvacuous integer sequents, 125 unknown by budget, 1 refuted. The latter is y² ≡ 0 (mod 11) and y ≡ 0 (mod 3) implies xy ≡ 0 (mod 6); counterexample x=1,y=33. None of these facts solves GTC.
