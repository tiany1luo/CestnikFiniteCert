# `CestnikFiniteCert` (`v0.1.0`): Standalone Lean 4 Finite Certificate for Cestnik's Nested Recurrence

- **Version**: `v0.1.0`
- **Maintainer & Publisher**: `tiany1luo`
- **License**: Apache License, Version 2.0 ([LICENSE](LICENSE); scope and third-party notices in [LICENSING.md](LICENSING.md) and [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md))
- **Toolchain**: `leanprover/lean4:v4.37.0-rc2` (`Std` only, zero Mathlib, zero external Lake packages)

This self-contained Lean 4 source and deterministic certificate generator package formalizes finite well-definedness of Cestnik's nested recurrence ([OEIS A399998](https://oeis.org/A399998))

$$a(0) = 0, \qquad a(n+1) = 1 + a\big(n - a(a(n))^2\big)$$

through **`n ≤ 366242872985157909402876744417033315273`** (in particular, through **`n ≤ 10^37`**).

## Certified Theorems

Exposed in [`src/F37CloseAudit.lean`](src/F37CloseAudit.lean):

- **`F37CloseAudit.throughTen37`**:
  `∀ n : Nat, n ≤ (10 : Nat)^37 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v`
- **`F37CloseAudit.throughFixedEndpoint`**:
  `∀ n : Nat, n ≤ 366242872985157909402876744417033315273 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v`

See [`THEOREMS.md`](THEOREMS.md) for the exact correspondence between `Mr002FormalF1.OptionMirror.a`, `Mr002FormalF1.Core.Prefix`, and the four proof stages.

## Verification Summary (`v0.1.0` Clean Windows Build)

- **Clean Windows kernel verification**: All `1,225` Lean modules (`52` static modules + `1,173` deterministically generated modules) covering `3,800,000` transitions, `3,800,001` visits, `5,475` contiguous `Q = 2^256` geometric blocks, and `9` P7-II anchor inequalities compiled from an empty proof library in an isolated Windows 11 environment (`lean.exe` v4.37.0-rc2, `Std` only, `-j 1 -s 32768`, `89 s / 4096 MiB` Win32 Job cap per module), together with both regression suites (`PilotTests`, `SeedBatchRejectTests`).
- **Standard axiom basis only**: Independent axiom probes confirmed `F37CloseAudit.throughTen37` and `F37CloseAudit.throughFixedEndpoint` depend solely on `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `@[implemented_by]`/`@[extern]`).
- **Observed resource envelope**: Approximately `154 min` elapsed wall clock (`9,326.6 s` conservative cumulative bounded runner time including 3 timeout/interruption continuations on the same frozen sources), peak `3,135.57 MiB` Job commit.
- **Explicit non-claims and scope limits**:
  - **Finite prefix only**: Does **not** prove global totality for all `n ∈ ℕ` or asymptotic behavior of OEIS A399998 (both remain open).
  - **Machine verification ≠ peer review**: Formal proofs and generators were built with substantial AI assistance (see [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md)); no independent human mathematical peer review has been conducted.
  - **Environment scope**: Tested on Windows (PowerShell 7 + Win32 Job enforcement). POSIX (`scripts/verify.py`) has not been cold-tested in baseline reproduction, and the package was not compiled directly inside the upstream `google-deepmind/formal-conjectures` workspace.

## Prior Literature Context

The target sequence definition in [`src/PrefixBridge.lean`](src/PrefixBridge.lean) mirrors [`FormalConjectures/OEIS/399998.lean`](https://github.com/google-deepmind/formal-conjectures/blob/3a3a61331eab83e486ac09b943742b60496a16e5/FormalConjectures/OEIS/399998.lean) (Apache-2.0). Structural double first-hit / forced-descent observations and earlier finite verification work appear on Left to Solve / Open Math Agents (`masmt555` [PR #123501](https://github.com/lefttosolve2/open-math-agents/pull/123501), `PythonProgrammer77` `#2657996`, `Lavi246` `#578408` to `3 × 10^10`, and `DoyeonKim3604` [PR #266016](https://github.com/lefttosolve2/open-math-agents/pull/266016) reporting 88 windows to `10^12`). Those external implementations were not executed within this harness; no priority claim is made, and this release reports solely the certified finite bounds above.

## Package Structure (`82` Files)

| Path | Contents |
|---|---|
| `LICENSE`, `LICENSING.md`, `licenses/` | Root Apache-2.0 license, scope declaration, and upstream `Apache-2.0.txt` |
| `lean-toolchain`, `lakefile.toml` | Pinned Lean `v4.37.0-rc2` toolchain and root Lake library (`CestnikFiniteCert`) |
| `src/` | `52` static verified `.lean` proof modules (`PrefixBridge`, `FiniteChecker`, word-batch theory, P7-II tail, final audit) |
| `generators/` | Deterministic Python >= 3.10 stdlib emitters (`emit_seed23.py`, `emit_seed23_batches.py`, `emit_cand47_seed.py`, `emit_cand47_geom.py`) and static inputs (`seed23_manifest.json`, `seed_build_plan.tsv`, `geom_bundles.json`) |
| `manifests/` | Canonical topological module closure (`1,225` modules): `BUILD_ORDER.txt`, `SOURCE_HASHES.json`, `EXPECTED_ARTIFACTS.json` |
| `scripts/` | `generate.py` (deterministic materializer + SHA-256 verifier), `verify_bounded.ps1` + `JobRunner.ps1` (Windows cold verifier), `verify.py` (POSIX runner / dry-run planner) |
| `tests/` | `test_suite.py` (offline verification & tamper tests) and `tests/lean/` (`PilotTests.lean`, `SeedBatchRejectTests.lean`) |
| Metadata docs | `THEOREMS.md`, `REPRODUCE.md`, `THIRD_PARTY_NOTICES.md`, `CITATION.cff`, `AI_DISCLOSURE.md` |

## Standalone Windows Reproduction (PowerShell 7)

Use a clean unpacked copy of this source package. Pass the installed, actual Lean `v4.37.0-rc2` executable (do not pass an `elan` shim), a locally installed Python ≥ 3.10 executable, and a fresh scratch directory outside the package. No private Git checkout or authentication is required.

```powershell
pwsh -NoProfile -File scripts/verify_bounded.ps1 -Scratch <new-directory> -LeanExe <lean.exe> -PythonExe <python.exe>
```

This runner creates an empty project library, does not inherit project `LEAN_PATH`, verifies source hashes, compiles one Lean job at a time, and separately checks both exact theorem statements and their axioms. It uses the bundled source-only `JobRunner.ps1` with a pre-resume Win32 Job check, runs both rejection test files, leaves an append-only record, and does not resume old caches. Offline consistency and SHA-256 checks can be run without Lean via `python tests/test_suite.py` or `python scripts/generate.py --verify-only`. See [`REPRODUCE.md`](REPRODUCE.md).
