# Architecture

## Layers

1. **Interface:** `cli.py` implements the common command grammar, `api.py` exposes `run` and `verify`. A single registry describes the 40 operations (31 M281, 6 M279, 3 M280).
2. **Transport:** `wire.py` handles bounded strict JSON, explicit integer semantics, regular-file input and exclusive output writes. The report envelope binds the declared mode, bank, request, scope, engine inventory, interface source fingerprint, and raw result. These hashes are checks of consistency, not digital signatures. A caller must retain the same request key order; some legacy engines depend on ordered feature declarations.
3. **Execution:** `api.py` checks all 68 hash-pinned engine files and snapshots the 42 runtime Python modules plus the fingerprinted interface and starts `_worker.py` with isolated Python flags. Request, bank, and verification certificate travel as separate bounded files in the same private temporary directory, rather than a redundant aggregate JSON copy. The subprocess imports the legacy modules only after the snapshot is verified. `adapter.py` routes the stable interface to their native solver/verifier and checks complete banks for downstream decisions.
4. **Engine:** `_engine/` retains the original filenames, local package structure, certificates, fixtures, and notices. Its 68 files are unmodified. No package is imported into the API process merely to execute a solver. This deliberate boundary avoids conflicting top-level names like `tools_m281` on the caller's import path.
5. **Testing and release review:** wrapper tests exercise the interface; historical tests are retained and run separately. The approval policy is not part of runtime. The private review bundle contains the gate and source inventory; it prevents building an approved public ZIP while approvals are pending.

## Data flow

```
explicit JSON -> CLI/API -> bounded input -> hash-pinned snapshot
                                     -> isolated worker -> native engine
                                     <- raw report + declared scope
explicit request + report + bank -> replay worker -> certificate verdict
```

A verified counterexample is a successful mathematical result. A valid partial report may certify only individual witnesses, not completeness. Source generation is not Lean kernel checking. A `COMPLETE` bank does not make a different, undeclared mathematical problem decidable.

## Design choices

- No mathematical algorithm was rewritten for the architectural refactor. Compatibility takes precedence over a cosmetic renaming of internal modules.
- No mandatory external packages, downloads, telemetry, or API subscription. Python 3.11+ is the declared minimum; this phase's local execution is Python 3.13 Linux.
- No automatic public release, no copied Git history, no automatic Lean or shell-code execution. Original M279 `--formal` needs excluded historical runtime components; M281 source generation is supported independently.
- Exact upstream reports are embedded rather than translated into a new mathematical schema. Legacy report extraction is explicitly not verification. Downstream bank consumers accept raw certificates or wrapped certificates and verify them against the request.
- Reproducible source and wheel construction are separate from publication. The versioned wheel and source should be generated only from the reviewed release snapshot.

## Extension contract

Add a new mode to the registry only after specifying its exact mathematical domain, budget semantics, input and report schema, native verifier or deterministic replay, and at least one positive and adversarial test. Additions to the immutable engine require a new reviewed inventory and version; do not edit its manifest to disguise changes. The public wrapper schema version is independent from the engine version.
