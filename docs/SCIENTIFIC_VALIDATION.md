# Scientific validation / Validación científica

The 68 original engine files remain unchanged. The new audit is a second implementation, not external peer review, a new theorem about GTC, or a substitute for checking the translation of a problem into the engine's language.

## Try it / Probalo

From the extracted source directory, or use the equivalent installed `researchforge-math` command:

```sh
python -B -m researchforge_math example crt-false --output question.json
python -B -m researchforge_math run crt question.json --output report.json
python -B -m researchforge_math science question.json report.json --output audit.json
python -B -m researchforge_math science-lean question.json report.json --output refutation.lean
```

The first audit repeats the original certificate verifier and runs an independent full-period residue check, if the declared budget permits. It verifies the *literal* sequent. `science-lean` exports a Lean file but does not run Lean. With a separately obtained trusted Lean 4 toolchain, run `lean refutation.lean` and inspect the axiom report. The private validation used Lean 4.36.0; only those exact checked sources have demonstrated kernel acceptance in that run.

En español: el primer comando crea el problema, el segundo genera un informe y el tercero lo contrasta de manera independiente. El cuarto exporta código Lean, pero no lo verifica en Lean. No hace falta instalar Lean ni SymPy para usar el núcleo o la auditoría científica local. El presupuesto de búsqueda puede agotarse: no se transforma en una prueba.

## Interpret reports / Cómo leer un resultado

| Evidence | Interpretation / Interpretación |
|---|---|
| Finite records or box | Only the declared samples or complete finite box; not an unbounded theorem. Solo los registros o la caja finita declarada. |
| Explicit integer witness | Refutes exactly the encoded universal implication when premise and negated conclusion hold. Refutación de la afirmación literal. |
| Native replay | Validity of the relevant certificate in its scope; not every descriptive field or timing counter. |
| Independent complete reference | Agreement of two algorithmic paths on the specified mathematical language or certificate. The math model itself must still be correct. |
| Independent bounded reference | Partial evidence only. A bounded search does not imply minimality or universal completeness. |
| Lean source generation | Text generated, not a kernel proof. |
| Lean kernel acceptance | The literal formal statement compiles with the stated toolchain and permitted axioms. It does not certify an unformalized translation or all other results. |
| External scientific review | Not performed in this phase. |

`native_replay.verified` is a Boolean from the original mathematical interface. A false value stops the audit. `reference.status` can be `REFERENCE_AGREES`, `REFERENCE_PARTIAL`, `DISCREPANCY`, `UNKNOWN_REFERENCE_BUDGET`, `UNKNOWN_REFERENCE_TIMEOUT`, `UNKNOWN_REFERENCE_RESOURCE`, `REFERENCE_ERROR`, or another explicit non-success state. `status=AUDIT_AVAILABLE` **alone does not mean success**; read the reference status, `claim_scope`, `coverage`, and all subchecks. `UNTRUSTED_DESCRIPTIVE_FIELDS` identifies discrepancies in selected report metadata. `SCIENTIFIC_DISCREPANCY` is a failed independent check, not automatic proof that the original theorem is false. The CLI exits 0 only for an available agreeing audit, 3 for an available incomplete reference, 2 for rejected or discrepant input. Even an agreeing audit has the declared coverage, not a claim of independent peer review.

En español: `REFERENCE_AGREES` significa acuerdo en el alcance indicado; `REFERENCE_PARTIAL` y `UNKNOWN_*` son inconclusos. `UNTRUSTED_DESCRIPTIVE_FIELDS` señala campos informativos que no quedaron respaldados. Una discrepancia obliga a investigar ambas implementaciones. Nunca confundir `AUDIT_AVAILABLE` con demostración. La salida incluye `kernel_checked=false` porque este comando no llama al núcleo de Lean.

## Reference methods / Métodos

- Congruences: direct enumeration on the complete common residue period; separate factor/component checks for local SAT and UNSAT reports.
- Monomial divisibility: rational arrangement vertices with a positive slack coordinate, exact integer exponent layers, meet closure and minimum products of distinct primes.
- Linear, affine and weighted banks: Bareiss minors, inclusion-exclusion, exact eventual counting polynomials, exceptional primes and a complete local-to-global minimum calculation when the budget allows it. Otherwise an explicitly bounded prefix or unknown.
- Basis and concepts: direct ternary marginals; independent forward set-cover DP for an optimal DNF in a fixed vocabulary.
- Certificates: rational primal-dual equality, integer cut trees, sparse polynomial identities and explicit witnesses, bottom-up element-order proof of primality.
- Rooted trees: direct label enumeration for small instances, periodic point extraction by repeated squaring for orbit models, independent divisor/label and observation checks for large instances. The latter remain conditional on the documented GTRE T6 classification. Not GTC.
- Affine rays: full residue table and Newton interpolation, not native expansion. Equal observations alone do not certify the truth of an undeclared target property.
- Finite-record campaigns: direct record evaluation, exact support/violation counts and disjoint challenge checks. No promotion to universal proof.

Reference entry points cover the 37 non-export operations, with budgets and mode-specific coverage. The three pre-existing Lean export modes have source-replay semantics, not independent kernel verification. The new `science-lean` exporter covers `crt`, `valuation`, `sharp`, `prove`, and `prove-batch` (single-goal literal cut sequents). It has an independent common-period table limit of 4096 assignments for true modular sequents. The valuation-to-divisibility and feature-to-linear-row bridges are not formalized by this exporter.

## Budgets and provenance / Presupuestos y procedencia

`--max-work` defaults to 200000; up to 100000000 reference work units. Work units are algorithm-specific, not seconds or a count of all elementary operations. `--seconds` and `--memory-mib` follow the existing interface ranges; native replay and reference have **separate** wall-clock budgets, and POSIX resource limits apply per worker where supported. Parent-process parsing and copying also use resources. Reference source files are copied to a separate temporary worker with an identifying hash. No network, no untrusted code execution, no automatic publication. This is not a security sandbox. The source/report hashes are consistency checks, not signatures, ownership evidence, or a guarantee of independent authorship.

For example, the complete historical ten-predicate banks need higher work budgets than tiny examples. The reference can be slower than the original solver; that is intentional. Some high-dimensional problems remain outside the budget. `REFERENCE_AGREES` does not certify the novelty of an assertion, the absence of all bugs, or the interpretation of an arbitrary user problem.

Para reproducir las campañas de auditoría, ver `reproducibility/science/README.md` en la distribución. SymPy es opcional y solo se usó como comparador externo en algunas pruebas de auditoría; el motor instalado no depende de él. El ejecutable de Lean no se incluye. En esta auditoría científica histórica no se verificaron Windows/macOS nativos ni se solicitó revisión por un matemático externo. La CI posterior de rc3 contrastó las operaciones de código fuente en ambos sistemas; no constituye revisión matemática externa.
