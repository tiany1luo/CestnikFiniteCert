# AI Usage and Contribution Disclosure

This verification artifact (`v0.1.0`) and its accompanying documentation were produced through human-directed multi-AI collaboration, under strict separation between **source generation**, **Lean 4 kernel checking**, **independent proof auditing**, and **maintainer release governance**.

## Summary of Roles and Artifacts

- **Maintainer and publisher (`tiany1luo`)**: Selected OEIS A399998 as the target problem, established mathematical acceptance gates, coordinated multi-AI workflows, approved the Apache-2.0 release scope (for material `tiany1luo` is entitled to license), and authorized the `v0.1.0` publication. **This is not a claim that a human wrote every proof, checked every line of Lean code, or performed mathematical peer review.**
- **Certificate architecture and deterministic source emitters**: AI assistants contributed substantially to designing the packed `NTree` seed layout, 16-lane word-batch page-tree checker, `Q = 2^256` piecewise-linear envelope schedule (`5,475` blocks), P7-II tail continuation, and stdlib-only Python emitters in `generators/`.
- **Formal Lean 4 proofs (`src/*.lean`)**: Machine-checked theorem statements and proofs in the `1,225`-module `F37CloseAudit` dependency graph were produced with substantial AI assistance in Lean `v4.37.0-rc2` without Mathlib, `sorry`, `admit`, `native_decide`, or custom axioms.
- **Verification runner & release packaging**: The bounded Windows cold-reproduction harness (`scripts/verify_bounded.ps1`, `scripts/JobRunner.ps1`), offline check suite (`tests/test_suite.py`), and release metadata (`README.md`, `REPRODUCE.md`, `LICENSING.md`) were assembled and validated with AI assistance under maintainer oversight.

## Verification Standard & Honest Boundaries

1. **Deterministic regeneration**: All `1,173` generated `.lean` modules are bit-for-bit deterministically regenerated from scratch by stdlib Python scripts in `generators/` and verified against `manifests/SOURCE_HASHES.json`.
2. **Cold Lean kernel execution (`v0.1.0` Windows baseline)**: An isolated empty proof library compiled all `1,225` modules on Windows 11 (`lean.exe` v4.37.0-rc2, `Std` only, `-j 1 -s 32768`) plus `PilotTests` and `SeedBatchRejectTests`, and verified via an independent theorem audit probe that `F37CloseAudit.throughTen37` and `F37CloseAudit.throughFixedEndpoint` depend strictly on `[propext, Classical.choice, Quot.sound]`.
3. **Non-claims**: Machine kernel checking is **not** independent human mathematical peer review. POSIX builds were not executed in the cold run, the code was not compiled directly inside the upstream `google-deepmind/formal-conjectures` repository, and global totality / asymptotics for all `n ∈ ℕ` remain open.
