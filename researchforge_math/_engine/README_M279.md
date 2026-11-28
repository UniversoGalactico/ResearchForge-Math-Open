# ResearchForge Math 3.73 — RF-M279 mass conjecture laboratory

Additive CLI release over the intact 3.72 core (existing MCP server and plugin versions remain 3.72.0). The new module is `tools_m279`; the entry point is `rf_m279.py`. No external dependencies for campaigns; selected linear sequents reuse the existing exact cuts checker and optionally the pinned Lean runtime.

## Reproduce

```sh
python rf_m279.py gtc --max-a 32 --limit 50000 --request-output gtc_request.json --output gtc_report.json
python rf_m279.py verify gtc_request.json --report gtc_report.json
python rf_m279.py refine gtc_request.json --base gtc_report.json --output refined.json
python rf_m279.py verify-refine gtc_request.json --base gtc_report.json --report refined.json
python rf_m279.py box examples/m279/integer_box.json --output box_report.json
python rf_m279.py verify-box examples/m279/integer_box.json --report box_report.json
python -m unittest discover -s tests/m279 -v
```

For arbitrary feature records, submit a JSON object with `features` (unique names), `rows` (exact integer vectors), `target` (a Boolean 0/1 column), `limit` (up to 200,000), and optional `seed`, `thresholds`, `moduli`, `min_support`, `holdout_percent`. Use `run request.json --output report.json` and `verify`. Candidate implications combine one or two linear inequalities or modular predicates, with additional third guards in `refine`. Distinct *syntactic* candidates can have identical observed signatures; counts of both are reported. Rows are deduplicated. Limits on feature count, memory and atom evaluations are explicit; a large input can be rejected instead of silently truncated. `box` enumerates the exact declared bounded integer domain using a restricted expression language, not arbitrary Python execution.

`prove` and `prove-batch` require a user-supplied interpretation JSON with `domain` (list of integer rows `[a1,...,an,c]` representing `a*x >= c`) and `target` (one such row). Coordinates follow the feature order excluding the Boolean target. They check consistency against in-domain records, then pass literal linear sequents to the existing exact engine. `--formal` optionally checks Lean; no automatic semantic equivalence to the original mathematical problem is claimed. `UNKNOWN` is allowed. Nonlinear and modular guards are not supported by this proof bridge.

## Evidence statuses

- `REFUTED_ON_RECORD`: a reproducible violating record exists; it is a mathematical counterexample only when the record is a faithful instance of the problem.
- `VACUOUS_ON_CORPUS`, `INSUFFICIENT_SUPPORT`: not successful conjectures.
- `SURVIVES_CORPUS`: finite evidence only, not a universal theorem. The holdout split is retrospective, not a fresh independent test.
- A verified `box` report covers the explicitly enumerated finite domain, not an infinite generalization.
- Proof bridge results concern the literal integer sequent; `lean_checked: true` only after a real kernel check.

GTRE adapter is restricted to rooted subdivided double stars (GTRE M27 AG07 T5), not the Graceful Tree Conjecture. Reports on other mathematical domains require explicit features/target or a new adapter, and correctness of those semantics is the user's responsibility. No GTC or H2 proof.
