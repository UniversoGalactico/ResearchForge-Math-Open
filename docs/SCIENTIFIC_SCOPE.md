# Scientific scope and evidence

ResearchForge's outputs are restricted to the exact request and engine model. The `scope` field is an upper bound, not a statement that every claim in a report is universally proved.

| Evidence type | What it can establish | What it cannot establish |
|---|---|---|
| Finite records / box | Observed refutation, finite classification, survival on tested inputs | Universal truth of survivors, fidelity of user-supplied labels |
| Observable collision | No function of the specified observables distinguishes two opposite-truth records | Impossibility of methods outside that vocabulary |
| Exact arithmetic bank | Universal Boolean implications within the declared arithmetic model, if complete and verified | Independent mathematical novelty or unrelated theorem |
| CRT / valuation / linear / ideal | Literal sequent or supported algebraic claim with its certificate and hypotheses | Unrestricted theorem proving; failure to find a proof does not refute the claim |
| Root-zero double stars | Restricted root-zero condition or counterexample to a specified fixed observation bank | Proof/refutation of GTC on all trees |
| Lean export | Generated source, reproducible under the source generator | Kernel acceptance until independently checked with Lean |

The three main versions M279–M281 are preserved, not recomputed as a new version of the mathematical engine. The wrapper's replay verifies the mathematical report in its declared scope; `verified=true` may mean a refutation was certified. Reports can contain both true and false laws. `UNKNOWN` means insufficient evidence or budget, not false. A valid partial report may contain witnesses; it must never be used as a complete bank.

The historical 1,574,640 count was a count of syntactic candidates over four exact banks, not a count of new independently original theorems. 167 historical and 395 additional literal Lean declarations were checked in the scientific audit; that is not the same as formalizing every arithmetic law. The Open Edition does not claim new mathematical discoveries from its packaging and validation work. Attribution of the restricted tree classification follows prior GTRE work and its documented antecedents, including Frank Van Bussel's 2004 work on 0-centred graceful trees (DOI 10.1016/S0012-365X(03)00152-3). Bibliographic novelty and rights are not established by automated replay.

The verifier explicitly returns `SOURCE_GENERATION_REPLAYED_NOT_KERNEL_CHECKED` for a reproduced Lean export. A successful partial-evidence replay returns `PARTIAL_EVIDENCE_REPLAYED`, never a statement of completeness.
