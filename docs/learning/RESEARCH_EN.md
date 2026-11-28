# Handbook for reproducible research

**Release candidate handbook.** Companion to the [course](EN.md). It does not replace mathematical review or grant publication rights.

## Choose the engine by the problem, not the number of hypotheses

| Question | Operations | Scope |
|---|---|---|
| What regularities occur in my data? | `campaign`, `freeze`, `audit`, `refine` | Finite records, not universal proof |
| Are my observables sufficient? | `observe`, `concept`, `threshold`, `alternation` | Obstruction relative to records or certified vocabulary |
| Does one fixed congruence imply another? | `crt`, `modular`, `periodic` | Literal statement; certificate or inconclusive result |
| What divisibility relations hold for arbitrary m? | `divisibility`, `linear`, `affine`, `weighted`, `valuation`, `sharp` | Supported grammars, integers and m≥2 |
| Which hypotheses are redundant? | `basis`, `discover`, `ranked`, `gaps`, `minimum-modulus` | Complete bank and specified vocabulary |
| Is there a proving polynomial identity? | `ideal`, `prove`, `prove-batch` | Bounded identity or cut search; failure to prove is not falsity |
| What about root-zero subdivided double stars? | `rooted-*`, `hybrid`, `hybrid-padic`, `gtc-dataset` | Restricted case; prior T6 where applicable, not GTC |

The [40-operation index](../OPERATIONS.md) and the lab provide examples. You do not need to master them all. Run `python -B -m researchforge_math describe NAME` to inspect a mode and `python -B -m researchforge_math lab --list` to list recipes. For an advanced recipe, begin with the example and change one variable at a time. See [compatibility](../COMPATIBILITY.md) for composing large requests.

## Protocol for an investigation

1. **Formalize.** Write quantifiers, domain, assumptions and conclusion. Identify how each symbol translates into supported input. Without an exact translation, do not claim that the result solves the original problem.
2. **Design.** Record seeds, example generation, label sources, budgets and exclusion criteria. Reserve fresh data before viewing results when applicable.
3. **Discover.** Run the appropriate engine. Keep the original JSON unchanged, including unknown and vacuous results.
4. **Attack.** Seek negative witnesses, degenerate cases (zero, negatives, small primes, composite moduli) and removable assumptions. For minimality, require a complete certificate, not merely the first observed witness.
5. **Replay.** Keep inputs, bank when required, output, version and hashes. Use `verify`, then `science` where supported. Native acceptance alone does not validate every descriptive field.
6. **Interpret.** Read scope, coverage, audit status and limits. Separate proved mathematics, observations, hypotheses, inferences and unresolved results.
7. **Communicate.** Write a human or formal proof where applicable; cite prior work and acknowledge AI assistance. Seek external reproduction before claiming novelty or broad reliability.

## Evidence types (not a difficulty ranking)

- **Finite sample:** result applies to the declared records or box; labels and universality are not established.
- **Explicit witness:** a true premise and false conclusion suffice to refute a correctly translated universal statement.
- **Exact certificate:** applies to the declared language and assumptions; may depend on a prior theorem.
- **Independent reference:** check whether the alternative method is complete or bounded. `REFERENCE_PARTIAL`, `UNKNOWN_*` and discrepancies never mean universal approval.
- **Literal Lean proof:** exporting is not checking; identify version, source, axioms and kernel result. A formal proof does not by itself validate a different informal translation.
- **External review:** someone outside development examines the reasoning, translation and evidence. This has not yet occurred for this candidate.

The scientific verifier uses `reference.status`, `claim_scope` and `coverage`. See [Scientific validation](../SCIENTIFIC_VALIDATION.md) for status meanings and exit codes. Work budgets are not comparable speed measurements across modes. The parent process uses resources too. The system is not a security sandbox.

## Record a finding

Copy [EXPERIMENT_TEMPLATE.md](EXPERIMENT_TEMPLATE.md) and fill it in before and after execution. Do not replace uncertainty with a subjective confidence score. Do not assert “new theorem” without a literature search. Distinguish rediscovery, implementation, generalization and original theorem.

**Correct conclusion example:** “In the literal three-predicate divisibility bank, m | xy ⇒ (m | x or m | y) is false. The certificate finds minimum modulus 4. I replayed the witness and certificate; I do not claim novelty for this elementary observation.”

**Incorrect conclusion example:** “ResearchForge proved all products behave this way because it tested a million hypotheses.”

## Comparing tools and contributing

ResearchForge uses specialized methods; it should not be marketed as a replacement for a general computer algebra system or proof assistant. A comparison needs a common domain, identical inputs, resource budgets, versions and success criteria, with unsupported cases disclosed. Lean checks formal statements and SymPy can serve as a reference for certain algebraic operations; no overall performance comparison was conducted. Consult `reproducibility/science/README.md` and the scientific validation guide for the precise scope. Do not publish a superiority benchmark without reproducible data.

To contribute, follow [CONTRIBUTING.md](../../CONTRIBUTING.md). A small contribution can be a counterexample, translation correction or bug-catching test. A discrepancy report is as valuable as a proof. Never share credentials, sensitive data or unauthorized third-party materials.
