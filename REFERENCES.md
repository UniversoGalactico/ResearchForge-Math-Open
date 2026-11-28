# References and attribution / Referencias y atribución

ResearchForge Math is an AI-assisted local research software project. Its methods combine established mathematics and project-specific implementations. Verification of a statement does not establish that the statement is original. No claim of human authorship is made for automatically generated expressions where not established.

## Mathematical antecedents

- Frank Van Bussel, *0-Centred and 0-ubiquitously graceful trees*, Discrete Mathematics 277(1–3), 193–218 (2004). DOI: https://doi.org/10.1016/S0012-365X(03)00152-3. The prior GTRE M27 AG07 T6 record explicitly identifies antecedents in this paper and in Van Bussel's thesis, Chapter 4, Theorems 4.4, 4.5 and 4.12. The bibliographic record and extracted text of the 2000 University of Toronto thesis, *Towards the Graceful Tree Conjecture* (Library and Archives Canada, MQ53395; OCLC 1006929582), were checked: Chapter 4, Theorem 4.4 explicitly addresses the two-branch, diameter-four case, and its proof discusses the divisibility and parity constraints. Theorem 4.5 addresses the other diameter-four trees. The scanned page images were unavailable to the release reviewer, and the exact equivalence of every printed formula and the project criterion has not been certified from the thesis. Do not describe T6's underlying classification as a wholly new theorem. T6 is used only for the specified central-root-zero subdivided double-star family. The mathematical code contains the implemented divisor criterion, not a general resolution of graceful trees.
- The Chinese remainder theorem, Smith normal form, prime valuations, Möbius inversion, elementary divisibility and rational duality are established mathematical tools; the project does not claim their discovery. For the precise implemented statements and proof arguments consult `researchforge_math/_engine/README_M281.md` and the literal Lean sources.
- GTRE M27 AG07, T6, internal research derivation in the archived project. The release retains the mathematical contract and attribution, not the private archive or any third-party article. This is not an external peer review.

## Software and optional tools

- Python (standard library, https://www.python.org/): separately obtained runtime. No Python interpreter is included.
- Tcl/Tk: optional platform GUI runtime, separately obtained with Python or through the system package manager.
- Lean 4 (https://lean-lang.org/): optional independent kernel for literal `.lean` files; binary not included. Validation used 4.36.0. Native Lean source export is not kernel checking.
- SymPy 1.14.0 (https://www.sympy.org/): optional comparator used only in selected reproducibility campaigns. Not a bundled or runtime dependency.
- Setuptools: build-time dependency, not a runtime package. markdown-it-py was used to generate the static educational HTML; no JavaScript or bundled library is required to read it.

Keep citations to original publications and preserve third-party notices if any later contribution includes third-party material. Cite the exact ResearchForge version and evidence, not an unissued DOI. See `docs/learning/CITATION_GUIDE.md`.
