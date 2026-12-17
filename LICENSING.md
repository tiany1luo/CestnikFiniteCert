# Licensing and Scope

## Project-Authored Materials (Maintainer & Publisher: `tiany1luo`)

- **License**: Apache License, Version 2.0 ([LICENSE](LICENSE))
- **Maintainer / Publisher**: `tiany1luo` (v0.1.0)
- **Scope**: The Apache-2.0 license grant applies strictly to the original materials in this repository for which the maintainer and publisher `tiany1luo` holds distribution and licensing rights (`51` non-third-party static Lean modules under `src/`, the stdlib Python emitters and specifications under `generators/`, verification and test scripts under `scripts/` and `tests/`, manifests under `manifests/`, and release documentation).
- **No Unfounded Authorship Claims**: Publishing and licensing this software and certificate artifact under Apache-2.0 does not assert that a human manually authored or peer-reviewed all formal proofs or AI-assisted components (see [AI_DISCLOSURE.md](AI_DISCLOSURE.md)).

## Third-Party Derivative Code and Runtime Dependencies

- **`src/PrefixBridge.lean`**: Derived from `google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/399998.lean`), licensed under **Apache License, Version 2.0**, Copyright 2026 The Formal Conjectures Authors. Modified to remove Mathlib dependencies and add standalone `Mr002FormalF1.Core.Prefix` bridge lemmas. The full Apache-2.0 license text is also preserved at [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt), and attribution details are recorded in [THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md).
- **Lean 4 Toolchain & `Std`**: `leanprover/lean4:v4.37.0-rc2` and its bundled `Std` library are licensed under **Apache License, Version 2.0** and are obtained separately via `elan` (not redistributed in this repository).
