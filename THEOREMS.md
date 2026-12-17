# Certified Mathematical Theorems (`CestnikFiniteCert`)

All theorem statements in this artifact are preserved verbatim with zero statement weakening and zero uncertified bound expansion.

## Target Recurrence Definition

In `src/PrefixBridge.lean` (`Mr002FormalF1.Core`), the sequence specification `Prefix a N` holds for `a : Nat → Nat` when `a 0 = 0` and for all `k < N`:
1. `a k ≤ k`,
2. `a (a k) * a (a k) ≤ k`, and
3. `a (k + 1) = 1 + a (k - a (a k) * a (a k))`.

`Mr002FormalF1.OptionMirror.a : Nat → Option Nat` is defined in `src/PrefixBridge.lean` via list-prefix recursion returning `some v` whenever all recursive indices stay within bounds and returning `none` otherwise. Lemma `Mr002FormalF1.OptionMirror.a_eq_some_of_Prefix` (`src/PrefixBridge.lean`) shows that if `Prefix f N` and `n ≤ N`, then `OptionMirror.a n = some (f n)`.

## Top-Level Certified Theorems (`src/F37CloseAudit.lean`)

1. **`F37CloseAudit.throughTen37`**
   ```lean
   theorem throughTen37 :
       ∀ n : Nat, n ≤ (10 : Nat)^37 → ∃ v, Mr002FormalF1.OptionMirror.a n = some v
   ```
   - Proved via `Cand47F37Final.all_defined_1e37`.
   - Scope: exact well-definedness of `Mr002FormalF1.OptionMirror.a` on `[0, 10^37]`.

2. **`F37CloseAudit.throughFixedEndpoint`**
   ```lean
   theorem throughFixedEndpoint :
       ∀ n : Nat, n ≤ 366242872985157909402876744417033315273 →
         ∃ v, Mr002FormalF1.OptionMirror.a n = some v
   ```
   - Proved via `Cand47F37Final.all_defined_final`.
   - Scope: P7-II arithmetic continuation (`src/P7IICertificate.lean`, `src/P7IITail.lean`, `src/TailContinuation.lean`, `src/TailArithmetic.lean`) anchored at `F37GeomAnchors.p7ii` extends well-definedness from `10^37` to `366242872985157909402876744417033315273`.

## Supporting Decomposition Inside `CestnikFiniteCert`

| Stage | Domain Covered | Lean Modules | Mechanism |
|---|---|---|---|
| Base Seed (`Seed23`) | `[0, 100000)` transitions, `[0, 100001)` visits | `Seed23`, `Seed23Batch*` (835), `Seed23VisitHeader`, `Seed23Seam65536`, `Seed23Slab*`, `C23FastVisit` | Packed binary `NTree` lookup, explicit kernel decidable step & visit checks |
| Extended Seed (`Cand47`) | `[0, 3800000]` (`a(3800000) = 2219`, `H = 2220`) | `WB*`, `WordBatchCore`, `Cand47Chunk*`, `Cand47Band*`, `Cand47Master`, `Cand47Pages*`, `WBSeedBatch_*` (57), `Cand47SeedJoin*`, `Cand47SeedClose` | 16-lane word-batch candidate mask sound verification + visit tracking |
| Geometric Envelope | `[3800000, 10^37]` (`5,475` segments, `Q = 2^256`) | `Cand47F37Bridge`, `F37Structured`, `F37GeomL*`/`J*`/`Master`/`Access`/`Base`/`B*`/`Sec*`/`Bundle*`, `F37GeomPartial`, `F37GeomAll` | Fixed-point `Q = 2^256` piecewise-linear lower/upper envelopes (`floorDiv` / `ceilDiv`) |
| Tail Anchors & P7-II Closure | `[10^37, 366242872985157909402876744417033315273]` | `F37Anchor`, `F37GeomAnchors`, `P7IICertificate`, `P7IITail`, `TailContinuation`, `TailArithmetic`, `Cand47F37Final`, `F37CloseAudit` | 3 anchor points × 3 inequalities (`9` envelope checks) feeding single/chain P7-II tail step |

## Non-Claims and Open Scope

- **No infinite totality proof**: The verified Lean development certifies only the finite prefix `[0, 366242872985157909402876744417033315273]`. Whether the recurrence remains well-defined for all `n : Nat` remains an open mathematical question.
- **Standard axiom basis only**: Cold audit confirmed `[propext, Classical.choice, Quot.sound]` only, with zero `sorryAx`, zero `native_decide`, zero custom axioms, and zero `@[implemented_by]`/`@[extern]` overrides.
- **Windows cold verification & boundaries**: All `1,225` modules compiled cleanly from an empty proof library on Windows under `leanprover/lean4:v4.37.0-rc2` (`Std` only; see `README.md` and `REPRODUCE.md`). POSIX cold compilation was not exercised, and machine verification does not constitute independent human peer review.
