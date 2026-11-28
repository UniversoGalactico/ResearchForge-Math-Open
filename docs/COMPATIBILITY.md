# Migration from historical interfaces

The 68 engine files retain their paths relative to `_engine/` and exact bytes. All 31 M281 `dispatch` operations are exposed, as are six M279 and three M280 operations. The unified interface does not expose the old MCP protocol or automatically execute Lean. For advanced uses, supply the original request schema; the adapter checks composite requests and complete banks.

| Historical operation | Unified operation | Notes |
|---|---|---|
| M279 run / verify | campaign | Same raw campaign; `verify` is the common command |
| M279 box / verify-box | box | Same bounded domain |
| M279 refine / verify-refine | refine | JSON includes `request`, `base`, optional `max_parents`, `max_new`, `per_parent` |
| M279 prove | prove | JSON includes `request`, `campaign`, `domain`, `target`, `law`; arithmetic only |
| M279 prove-batch | prove-batch | Same, but `limit` instead of `law`; arithmetic only |
| M279 gtc | gtc-dataset, then campaign | Request with `max_a`, `limit`; restricted root-zero data |
| M280 freeze | freeze | Same training request |
| M280 audit | audit | JSON with `training`, `challenge`, `frozen`; frozen report is replayed |
| M280 periodic batch | periodic | JSON with training, challenge, frozen, audit, target; optional `limit`, `cap`; checks held-out interpretation too |
| M281 dispatch | same operation name | Bank-consuming operations accept `--bank` and `--kind` |
| M281 lean-* | same operation name + `lean-source` | Source generation, not kernel check |

Use `researchforge-math raw report.json --output native.json` to extract the original result. This checks consistency of the stored result hash, not mathematical correctness. Keep the original input for replay. JSON object key order should be preserved when rebuilding a request (M279 boxes and some feature construction depend on it). Raw native reports are accepted as banks only after exact native verification; embedded historical reports for composite requests are also checked by their respective operations.

The wrapper's limits are explicit and may differ from unguarded historical CLIs. Some historical campaigns require larger memory/time limits or smaller partitions. Direct legacy commands retain their original limitations and are not the supported safe interface. The M279 optional formal bridge (`--formal`) depends on historical M272/plugin code deliberately excluded from this distribution; use a reviewed external formal toolchain if necessary. The research archive and all excluded files remain intact in the original private distribution.

The unified `prove` verifier replays the original M277 cutting-plane proof tree or concrete integer counterexample, rather than rerunning the proof search. A batch replays every proven/refuted slot and checks the order and scope of its selected candidates. An unknown slot only records a well-formed incomplete attempt; it is not mathematical evidence, and the batch is marked `PARTIAL_LITERAL_LINEAR_BATCH`. A single unknown result cannot be certified.

### Assemble large composite requests without editing reports

For example, after freezing `training.json` and preparing disjoint `challenge.json`:

```sh
researchforge-math compose --field training=training.json --field challenge=challenge.json --certificate frozen=frozen.json --output audit-input.json
researchforge-math run audit audit-input.json --output audit-report.json
researchforge-math verify audit-input.json audit-report.json
```

The `compose` command only accepts explicitly named files. It extracts the native report from a package envelope after checking its stored hash. It never follows paths found inside JSON or treats extraction as verification. Duplicate field assignments and existing output files are rejected. For extra scalar options use a strict JSON object via `--base`.

## Namespace change in Open Edition rc2

The public package uses the distribution `researchforge-math`, the console command `researchforge-math`, and the import namespace `researchforge_math`. Do not install `researchforge` from PyPI expecting this tool: it is an unrelated project. Use a separate virtual environment for the authorized wheel. The original private rc1 files and all 68 engine files remain available unchanged in their original archives.

The namespace and release version change intentionally changes the wrapper fingerprint. Old rc1 **result envelopes and saved sessions** must be replayed with their original rc1 source/wheel; direct rc2 replay rejects the different wrapper version/fingerprint. A bank supplied as an old envelope can still be unwrapped and validated as a raw mathematical bank by the engine; that is not verification of the old wrapper metadata. Native M279–M281 certificates and data fixtures are unchanged. For a new rc2 envelope, rerun the literal request in rc2 and verify it; for historical raw certificates, the exact evidence reproducer still works. Do not rewrite metadata to disguise an old report.

## rc3 portability repair

The 68 historical engine files are unchanged. rc3 deliberately omits `RLIMIT_AS` on macOS, retaining other applicable POSIX limits and the parent timeout. Windows and macOS do not have a promised hard worker memory cap. rc2 and rc3 wrapper fingerprints differ; verify old envelopes with their own release, or rerun the request to obtain an rc3 report. Native mathematical certificates remain unchanged.
