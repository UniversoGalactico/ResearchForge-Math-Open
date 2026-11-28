# ResearchForge Math 3.75.0rc3 — release candidate

This is the first proposed Open Edition of the recent research engines M279–M281. It is a prerelease, not a peer-reviewed general-purpose theorem prover.

- 40 native operations behind one CLI and API; bilingual Studio, guided claims, CSV exploration and a 40-recipe laboratory.
- No AI subscription, service account, telemetry or third-party Python runtime package is required for the core. Tk is optional for the desktop GUI.
- Independent mathematical reference checks with explicit budgets; native replay and Lean source export are distinct from Lean kernel checking.
- Eight bilingual lessons with exact executable examples, exercises and solutions, plus an offline Learning site.
- Historical arithmetic certificates, a reproducible 32-campaign reference suite plus native replay, 321 formal request/certificate records and eight Lean sources. No executable Lean toolchain or full private archive is shipped.

Known limitations: the local test environment was Linux/Python 3.13.5. Private source CI for rc3 passed all 12 combinations of Linux, Windows and macOS with Python 3.11–3.14. This does not establish native GUI accessibility or performance of all workloads. The resource limiter is not a security sandbox; POSIX-specific limits are not promised on Windows. rc3 omits RLIMIT_AS on macOS while retaining the other available limits and wall-clock timeout; no hard memory cap is promised on either platform. External mathematical review, independent novice trials and screen-reader trials have not been performed. No GTC or RH solution is claimed. Unknown and partial outputs must remain distinct from proven statements.

The original 68 mathematical files are preserved byte for byte. The first release intentionally omits legacy MCP, old experimental modules, historical bundles and external optional toolchains. Larger archive releases may follow separate rights and technical review.

The installed command and import namespace were made distinct from an unrelated public `researchforge` project before the first open release. Existing private rc1 reports must be verified with their original wrapper; raw mathematical certificates are unchanged. See `docs/COMPATIBILITY.md`.

rc3 is a portability revision of rc2, following an observed macOS CI failure. The mathematics is unchanged. The initial source-only CI skipped wheel installation. Private CI can now test a disposable wheel with the existing engine notice without committing a root license or publishing an artifact. Public CI requires the authorized root notice.
