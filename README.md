# ResearchForge Math — 3.75 Open Edition

**Release candidate 3.75.0rc3 · Local, AI-assisted mathematical research software.** Read the license and limitations supplied with an authorized release. This prerelease is not peer reviewed. See `RELEASE_NOTES.md` and `REFERENCES.md`.

ResearchForge explores explicit mathematical questions using exact integer arithmetic, finite-record search, counterexample certificates, and several restricted proof engines. It is **not a solver of arbitrary open problems**. A candidate that survives a dataset is not a theorem. The rooted-tree tools concern a restricted root-zero classification, not the Graceful Tree Conjecture.

## Start with no programming / Empezá sin programar

See [START_HERE.md](START_HERE.md) for the bilingual guide, graphical Studio, terminal fallback and troubleshooting. Run `python -B -m researchforge_math studio` or `python -B -m researchforge_math guide`.

## Learn / Aprendé

[Learning hub / Centro de aprendizaje](docs/learning/INDEX.md): eight lessons in Spanish and English, exercises, answer keys, exact examples and a research handbook. [Contribution guide](CONTRIBUTING.md) and citation guidance describe how to participate responsibly. Open the offline Learning portal at `docs/site/index.html`.

## Quick start / Inicio rápido

Required: Python 3.11 or newer (source portability checks passed on Linux, Windows and macOS for Python 3.11–3.14 in private CI; optional GUI and installation coverage are separately reported). No network, external package, AI subscription, API key, or Lean installation is required for the demonstration.

Extract this source tree. The import namespace is `researchforge_math`; the installed command is `researchforge-math`. Do not install the unrelated PyPI package named `researchforge`. In a terminal opened in the directory containing `researchforge_math/`, run:

```sh
python -B -m researchforge_math doctor
python -B -m researchforge_math demo
```

Windows with the standard Python launcher: `py -3 -B -m researchforge_math demo` (the command-line Python workflow passed Windows CI).

The demonstration generates a counterexample to “if m divides xy, then m divides x or y” for arbitrary integers m >= 2. It also verifies the true implication “if m divides x, then m divides xy.” Both results use the declared divisibility model; the counterexample is m=4, x=y=2.

En español: extraé la carpeta, ejecutá las dos órdenes y observá una refutación y una demostración aritmética. No hace falta instalar dependencias. El ejemplo se comprueba localmente; no llama a una IA.

## A reproducible experiment / Experimento reproducible

```sh
python -B -m researchforge_math example demo --output question.json
python -B -m researchforge_math run pipeline question.json --output report.json
python -B -m researchforge_math verify question.json report.json
```

The last command must report `"verified":true` for the unchanged demo. It verifies the evidence and classification, **not the truth of every conjecture**. The JSON report retains its native result, hashes, and scope. Use new output filenames: the interface never overwrites existing files. For multi-stage experiments, `compose` assembles composite requests from existing JSON reports without manually copying thousands of lines; see the compatibility guide.

Explore all available operations:

```sh
python -B -m researchforge_math modes
python -B -m researchforge_math describe discover
python -B -m researchforge_math example
```

## Package layout

- `researchforge_math/`: unified local Python interface; no runtime package dependencies.
- `researchforge_math/_engine/`: 68 original hash-pinned files from M279–M281 and their dependencies, including tests and formal source. Internal legacy CLIs are preserved for provenance, not recommended as the public entry point.
- `researchforge_math/examples/`: input examples for the unified interface.
- `tests/`: wrapper integration and negative tests.
- `docs/`: architecture, scope, operation index, and migration notes.

The previous full research archive stays private and unchanged. The selected engine does not include the optional old M279 Lean runtime or historical MCP server. M281 Lean exporters generate source only. They never execute it.

See `docs/ARCHITECTURE.md`, `docs/OPERATIONS.md`, `docs/COMPATIBILITY.md`, `docs/SCIENTIFIC_SCOPE.md`, and `docs/SECURITY.md`. The bilingual interface includes an independent scientific reference and a literal Lean source exporter. Reproduction scripts and exact input fixtures are provided in `reproducibility/science/`.

## Scientific audit / Auditoría científica

See [docs/SCIENTIFIC_VALIDATION.md](docs/SCIENTIFIC_VALIDATION.md). Use `researchforge-math science question.json report.json` (add `--bank` when required) for native replay plus a separate bounded reference. Read `reference.status` and `coverage`; agreement is not a universal claim about an undeclared problem. Use `researchforge-math science-lean` for literal proof source generation; it does not run Lean. No new runtime dependencies.

## Python API

```python
from researchforge_math.api import run, verify

q = {"variables": 2, "atoms": [[1, 0, 1], [0, 1, 1], [1, 1, 1]]}
bank = run("divisibility", q)
claim = {"request": q, "formula": ["implies", 2, ["or", 0, 1]]}
report = run("decide", claim, bank=bank)
assert verify(claim, report, bank=bank)["verified"] is True
print(report["status"])
```

`run` and `verify` launch a bounded subprocess containing an exact snapshot of the bundled engine. Callers may need to raise the documented time and memory budgets for large campaigns. The wrapper is not an operating-system sandbox for malicious code.
