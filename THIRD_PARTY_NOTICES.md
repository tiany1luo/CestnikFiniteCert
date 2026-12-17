# Third-Party Notices

This standalone release package depends ONLY on the Lean 4 compiler toolchain and standard library (`leanprover/lean4:v4.37.0-rc2`, `Std`). It has **zero Mathlib dependency** and **zero third-party Python dependencies** (Python standard library only).

## 1. Formal Conjectures Statement Attribution (`src/PrefixBridge.lean`)

- **Upstream source**: `google-deepmind/formal-conjectures`, file `FormalConjectures/OEIS/399998.lean`.
- **License**: Apache License, Version 2.0 (see [licenses/Apache-2.0.txt](licenses/Apache-2.0.txt)).
- **Copyright**: Copyright 2026 The Formal Conjectures Authors.
- **Modifications**: Extracted and adapted into a standalone self-contained module (`Mr002FormalF1.OptionMirror` and `Mr002FormalF1.Core.Prefix`) removing Mathlib imports and bridging the partial option-valued recursion to prefix proofs on `Nat → Nat`.

## 2. Lean 4 Toolchain and Standard Library (`Std`)

- **Component**: Lean 4 (`v4.37.0-rc2`), Lake, and bundled `Std` library (`import Std` used in `src/TailArithmetic.lean`).
- **License**: Apache License, Version 2.0.
- **Note**: Not redistributed inside this source package; fetched by `elan` / `lake` according to `lean-toolchain`.

## 3. Prior Literature Context (Non-Code)

The mathematical recurrence (`a(0) = 0`, `a(n+1) = 1 + a(n - a(a(n))^2)`) and finite verification strategies build upon OEIS / Lean / community discussions documented in `README.md` and technical accompanying notes. No third-party proof scripts from external contributors are bundled verbatim outside the adapted Apache-2.0 `PrefixBridge.lean` mirror above.
