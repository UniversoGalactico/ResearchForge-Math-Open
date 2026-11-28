# Learn mathematics with ResearchForge

**Release candidate course.** A local course for students, teachers and researchers. Entry level: integer multiplication and division. No programming is needed until the last lesson.

## Learning path

| Lesson | What you will learn | Prerequisite |
|---|---|---|
| 1 | Refute and prove an implication | Integer division |
| 2 | Find the limits of a claim | Powers |
| 3 | Formulate your own problem | Basic logic |
| 4 | Discover conjectures from data | Tables |
| 5 | Refute whole families of explanations | Functions |
| 6 | Audit a certificate and export to Lean | JSON files |
| 7 | Understand a mathematical bank and an optimal bound | Exponents |
| 8 | Conduct reproducible research | Basic Python (optional) |

Work from the extracted source directory. Commands use `python`; if your system uses `python3` or `py -3`, replace only that name. Requires Python 3.11+; tested on Linux with Python 3.13.5. The graphical window requires Tk; the terminal does not. See [Start here](../../START_HERE.md) for installation and troubleshooting. Choose new filenames for results: the program never overwrites files.

## 1. Your first refutation

**Goal:** distinguish an example from a proof. In mathematics, `m | x` means there is an integer k with x = mk. An implication A ⇒ B is false only when A is true and B is false.

Open Studio with `python -B -m researchforge_math studio`, select “Product divisibility” and analyze. If there is no display, run:

```sh
python -B -m researchforge_math checkup --self-test --lang en
python -B -m researchforge_math guide --preset product --lang en --save l1_product.json
python -B -m researchforge_math guide --replay l1_product.json --lang en
python -B -m researchforge_math guide --preset true --lang en
python -B -m researchforge_math guide --preset vacuous --lang en
```

Expected result: m=4, x=y=2 refutes “if m divides xy, it divides x or y.” The remainders are 0, 2 and 2. The engine also certifies that 4 is the smallest modulus in the integer domain m≥2. “m divides x ⇒ m divides xy” is true: if x=mk, then xy=m(ky). A contradictory premise produces vacuous truth, not an observation of a realizable situation.

**Exercise 1.** Why does m=6, x=2, y=3 also refute the first claim but not the second? Why do a hundred positive examples not prove a universal law?

## 2. A refutation that appears late

**Goal:** understand why testing small moduli can be misleading. The deep example from the M281 monomial bank asks:

- m does not divide x²; m does not divide y².
- m² divides xy²; m³ does not divide x²y².
- Does it follow that m³ does not divide x³y?

```sh
python -B -m researchforge_math guide --preset deep --lang en --save l2_deep.json
python -B -m researchforge_math guide --replay l2_deep.json --lang en
```

The certified counterexample is m=480, x=144, y=1000. The remainders in the order above are 96, 160, 0, 55,296,000 and 0. The last zero contradicts the conclusion. Minimality of the modulus does not follow from this witness alone: it comes from an exact bank of divisibility patterns. The historical M281 classification also shows that a refutation requires at least three distinct primes. This does not establish bibliographic novelty, which was not evaluated.

**Exercise 2.** Factor 480. What can you conclude if your program only tests moduli up to 100 and finds no counterexample?

## 3. Write your own claim

**Goal:** interpret a request before trusting the result. In Studio, use the visual builder or type a claim. In the text language, `|` means divides, `!|` means does not divide, `and` is conjunction, `or` is disjunction and `=>` is implication. Parentheses specify scope. The symbol `m` is the variable modulus, not an assignable constant.

```sh
python -B -m researchforge_math guide --claim '(m | x and m | y) => m^2 | x*y' --lang en
python -B -m researchforge_math guide --claim '(m | x and m | y) => m | x+y' --lang en
python -B -m researchforge_math guide --claim 'm | x+y => m | x' --lang en
```

The first two are true: writing x=ma and y=mb proves the conclusions. The third is false: with m=2 and x=y=1, the sum is divisible and x is not. The interface supports monomials with coefficient ±1 or integer affine forms, up to six predicates and three variables; it does not mix nonlinear monomials with arbitrary sums. Syntax or budget errors are not refutations. Always read the interpreted statement.

**Exercise 3.** Write a sufficient condition for m² to divide xy. Then propose a stronger condition that is unnecessary and find a counterexample to its necessity.

## 4. Conjectures from data

**Goal:** separate discovery from validation. In Studio's data tab, explore CSV data with integer columns and a 0/1 target. This course uses synthetic records of the property “6 divides xy.” The training and challenge sets are disjoint in x,y. This does not establish independent provenance: they share the same generating rule.

```sh
python -B -m researchforge_math table --csv docs/learning/training.csv --limit 100 --lang en --save l4_data.json
python -B -m researchforge_math table --csv docs/learning/training.csv --challenge docs/learning/challenge.csv --analysis audit --limit 100 --lang en --save l4_challenge.json
python -B -m researchforge_math table --replay l4_challenge.json --lang en
```

The first report classifies hypotheses on the records. The second freezes hypotheses using only training and examines them on the challenge set. A surviving hypothesis is not a theorem. The number of universal proofs is zero. A refutation on data is mathematically meaningful only if its row and label are correct. Do not include personal information or confidential files: saved sessions contain the data.

**Exercise 4.** Consider “if x ≥ 0, then 6 divides xy.” Find a contrary row. Why should you avoid changing the challenge set every time a hypothesis fails?

## 5. Refute a whole family of formulas

**Goal:** detect insufficient observables. The records in `collisions.json` are (x,y,P): (1,1,0), (1,2,1), (2,1,1). If only x is known, the first two rows have the same x and different P. If only y is known, the first and third have the same y and different P. No function of x alone, y alone or no variables can decide P on these records.

```sh
python -B -m researchforge_math run observe docs/learning/collisions.json --output l5_observations.json
python -B -m researchforge_math verify docs/learning/collisions.json l5_observations.json
python -B -m researchforge_math science docs/learning/collisions.json l5_observations.json --output l5_audit.json
python -B -m researchforge_math lab --recipe concept --lang en
```

Expect 3 of 4 refuted subsets in the observation example. A collision certifies the failure of every function of that vocabulary on the declared records. That {x,y} distinguishes these three records does not establish universal sufficiency. The `concept` lab instead uses a literal bank of certified patterns.

**Exercise 5.** Mentally add (1,1,1). What happens to the possibility of a function of x and y? What should you investigate before making a claim about the real property?

## 6. Replay and audit a result

**Goal:** distinguish a certificate, an independent check and a formal proof. A congruence sequent is an implication between remainder conditions. The literal `crt-false` example has an integer counterexample. The scientific auditor uses independent enumeration of the common period when its budget permits.

```sh
python -B -m researchforge_math example crt-false --output l6_question.json
python -B -m researchforge_math run crt l6_question.json --output l6_result.json
python -B -m researchforge_math verify l6_question.json l6_result.json
python -B -m researchforge_math science l6_question.json l6_result.json --output l6_audit.json
python -B -m researchforge_math science-lean l6_question.json l6_result.json --output l6_proof.lean
```

Open the JSON files in a text editor. Expect `verified: true` and `REFERENCE_AGREES` in `reference.status`. Read `claim_scope` and `coverage` too. `AUDIT_AVAILABLE` alone is not enough. `science-lean` exports text; if you obtain a trusted compatible Lean, you can run `lean l6_proof.lean` and inspect the axioms. The course does not install Lean or promise that every version accepts the source. Phase 4 checked 562 literal declarations in Lean 4.36.0, not every engine law.

**Exercise 6.** Make a copy of the report and change one character in the witness without updating its hash. Try verifying the copy. Does a valid hash establish authorship? Does a disagreement between verifiers establish that a conjecture is false?

## 7. From examples to exact laws

**Goal:** read a certified predicate bank. For two variables, `[1,0,1]` represents m | x, `[0,1,1]` represents m | y and `[1,1,1]` represents m | xy. The last integer is the power of the modulus. Predicate indexes start at zero. The bank classifies realizable patterns for all integer moduli m≥2, not just small examples.

```sh
python -B -m researchforge_math example divisibility-small --output l7_bank_input.json
python -B -m researchforge_math run divisibility l7_bank_input.json --output l7_bank.json
python -B -m researchforge_math example decide --output l7_question.json
python -B -m researchforge_math run decide l7_question.json --bank l7_bank.json --output l7_result.json
python -B -m researchforge_math verify l7_question.json l7_result.json --bank l7_bank.json
python -B -m researchforge_math lab --recipe sharp --lang en
python -B -m researchforge_math lab --recipe rooted-factor --lang en
```

The `decide` query refutes the product law. In `sharp`, m⁵ | x³ and m⁷ | y⁴ give the rational bound 2·5/3+3·7/4=103/12 on the normalized valuation of x²y³. The largest guaranteed integer exponent is 8: round the rational bound down for a uniform guarantee over m; the engine constructs evidence that 9 is not guaranteed. By hand, take m=p¹², x=p²⁰, y=p²¹; x²y³=p¹⁰³ and 9·12=108>103. The tree recipe instead concerns a restricted root-zero classification of subdivided double stars. It neither proves nor refutes the general Graceful Tree Conjecture (GTC).

**Exercise 7.** Why is the m=p¹² example enough to rule out exponent 9? Why could a tree with no root-zero labeling still be graceful?

## 8. Your first reproducible investigation

**Goal:** give a result to someone else. Save the literal question, assumptions, data and provenance, version, commands, budgets, result, audit and limitations. Check that a counterexample satisfies the premise and contradicts the conclusion. Do not publish private data or unauthorized reports.

If you know Python, this API uses the same paths as the command line. Run from the source directory (if you save the file elsewhere, first install the release wheel or configure the import environment):

```python
from researchforge_math.api import run, verify
q = {"variables": 2, "atoms": [[1, 0, 1], [0, 1, 1], [1, 1, 1]]}
bank = run("divisibility", q)
claim = {"request": q, "formula": ["implies", 2, ["or", 0, 1]]}
report = run("decide", claim, bank=bank)
assert verify(claim, report, bank=bank)["verified"] is True
print(report["status"])
```

The expected result is a refutation, not a proof of the original formula. Continue with the [research handbook](RESEARCH_EN.md), [operation index](../OPERATIONS.md) and [scientific validation guide](../SCIENTIFIC_VALIDATION.md).

**Exercise 8.** Choose a claim. Before running it, record the domain, what counts as a counterexample and what you would accept as evidence of truth. After running, ask someone to reproduce the report without further explanations.

## Suggested solutions

1. For 6, the product 2·3 is divisible and neither factor is. The second implication cannot be refuted by this case because its premise m | x is false. A finite collection of positive examples does not cover all integers.
2. 480 = 2⁵·3·5. You can only report that no counterexample appeared in the domain actually examined. Universal truth does not follow.
3. m | x and m | y is sufficient. It is not necessary: m=4, x=16, y=1 gives 16 divisible by m² though m does not divide y.
4. For example x=1, y=1. Changing the challenge after observing its failures introduces selection and can hide refutations; reserve fresh data for the next round.
5. Every function of (x,y) is now refuted on these records too. Check contradictory labels, missing variables and provenance before drawing a conclusion about the real problem.
6. A modification breaks report consistency. Hashes neither identify an author nor certify mathematics. Disagreement means both methods need investigation.
7. With those exponents, the premises hold with equality and the product is not divisible by p¹⁰⁸. The root-zero restriction is stronger than existence of some graceful labeling.
8. There is no single answer. Use the handbook template and keep inconclusive results as well.

**Next step:** reproduce a result you did not generate and document a concrete question. Open research begins with checkable results, not promises to solve open problems.
