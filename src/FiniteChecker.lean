/-
  MR002-FORMAL-F1-PILOT: Sound finite certificate checker (seed + B2 piecewise-linear bounds).
  Pure Lean 4.37.0-rc2 core (no Mathlib dependency; zero sorry/admit/custom axioms/native_decide).

  Follows the Phase 4V verification protocol (`independent_certificate.py`, commit `a70c706e`)
  and F0 `FORMALIZATION_PLAN.md` §2:
  - Lossless little-endian UInt32 seed decoding (`decodeSeedLE`).
  - Independent seed verification + divide-and-conquer range checking (O(log N) recursion depth)
    and chunk-linking lemmas (`Prefix` from verified ranges).
  - Checked `first` / `lastLe` summary verification (never trusting external summaries).
  - Unified scaling factor `SCALE = 2^256`, strict block ordering, exact integer slope divisibility,
    non-crossing bounds, seed junction checks, interior translated-knot walk, and target clipping.
  - Structured error reporting (`CheckError`) returning stage, blockId, constraint, and witness.
  - Soundness theorem (`checkCertificate_sound` / `checkByteSeedCertificate_sound`):
    acceptance implies existence of a genuine `Core.Prefix a cert.target`.
  - `checkWithSummary_sound_bound` also certifies the envelope built from the submitted knots.
-/
import PrefixBridge

namespace Mr002FormalF1

namespace FiniteChecker

open Core

/-- Unified dyadic scaling denominator `S_d = 2^256`. -/
def SCALE : Nat := 2 ^ 256

theorem scale_pos : 0 < SCALE := by decide

/-- Floor division `floor(y / SCALE)` for non-negative `Nat`. -/
def floorDiv (y : Nat) : Nat := y / SCALE

/-- Ceiling division `ceil(y / SCALE)` for non-negative `Nat`. -/
def ceilDiv (y : Nat) : Nat := (y + SCALE - 1) / SCALE

/-- Balanced binary tree for O(log N) kernel lookups without `List.get` O(N) scan. -/
inductive NTree where
  | empty
  | leaf (v : Nat)
  | node (l r : NTree)
  deriving Repr, DecidableEq, Inhabited

/-- Lookup at index `i` with tree height `h`. -/
def NTree.get (t : NTree) (i : Nat) : Nat → Nat
  | 0 => match t with | .leaf v => v | _ => 0
  | h + 1 =>
    match t with
    | .node l r =>
      let half := 1 <<< h
      if i < half then l.get i h else r.get (i - half) h
    | _ => 0

inductive Stage where
  | encoding
  | seed
  | summary
  | polygon
  | block
  deriving Repr, DecidableEq, Inhabited

structure CheckError where
  stage : Stage
  blockId : Nat
  constraint : String
  witness : Nat
  deriving Repr, DecidableEq, Inhabited

structure Knot where
  x : Nat
  g : Int
  f : Int
  deriving Repr, DecidableEq, Inhabited

structure Segment where
  leftX : Nat
  rightX : Nat
  g0 : Nat
  f0 : Nat
  slopeG : Nat
  slopeF : Nat
  deriving Repr, DecidableEq, Inhabited

structure Certificate where
  seed : Array Nat
  knots : Array Knot
  target : Nat
  deriving Repr, DecidableEq, Inhabited

structure ByteSeedCertificate where
  seedBytes : ByteArray
  knots : Array Knot
  target : Nat
  deriving Inhabited

structure CheckReport where
  seedEnd : Nat
  target : Nat
  numBlocks : Nat
  maxSeedHeight : Nat
  deriving Repr, DecidableEq, Inhabited

/-! ### 1. Lossless Little-Endian UInt32 Seed Decoding -/

def decodeWordLE (b0 b1 b2 b3 : UInt8) : Nat :=
  b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat

def decodeSeedLE (bs : ByteArray) : Except CheckError (Array Nat) := do
  if bs.size < 4 || bs.size % 4 != 0 then
    throw { stage := .encoding, blockId := 0, constraint := "seed_byte_length", witness := bs.size }
  let count := bs.size / 4
  let mut out : Array Nat := Array.mkEmpty count
  for i in [0:count] do
    let off := 4 * i
    let w := decodeWordLE (bs.get! off) (bs.get! (off + 1)) (bs.get! (off + 2)) (bs.get! (off + 3))
    out := out.push w
  return out

def encodeWordLE (v : Nat) : UInt8 × UInt8 × UInt8 × UInt8 :=
  (UInt8.ofNatLT (v % 256) (Nat.mod_lt _ (by decide)),
   UInt8.ofNatLT ((v / 256) % 256) (Nat.mod_lt _ (by decide)),
   UInt8.ofNatLT ((v / 65536) % 256) (Nat.mod_lt _ (by decide)),
   UInt8.ofNatLT ((v / 16777216) % 256) (Nat.mod_lt _ (by decide)))

theorem decode_encodeWordLE {v : Nat} (hv : v < 2 ^ 32) :
    let (b0, b1, b2, b3) := encodeWordLE v
    decodeWordLE b0 b1 b2 b3 = v := by
  dsimp only [encodeWordLE, decodeWordLE]
  simp only [UInt8.toNat_ofNatLT]
  omega

/-! ### 2. Seed Verification & Divide-and-Conquer Chunking -/

def checkSeedInit (a : Nat → Nat) : Except CheckError Unit :=
  if a 0 == 0 then .ok ()
  else .error { stage := .seed, blockId := 0, constraint := "bad_seed_init", witness := a 0 }

def checkSeedStep (a : Nat → Nat) (n : Nat) : Except CheckError Unit :=
  let cur := a n
  if cur ≤ n then
    let b := a cur
    let shift := 1 + b * b
    if shift ≤ n + 1 then
      let p := (n + 1) - shift
      if a (n + 1) == a p + 1 then
        .ok ()
      else
        .error { stage := .seed, blockId := n, constraint := "bad_seed_step", witness := a (n + 1) }
    else
      .error { stage := .seed, blockId := n, constraint := "seed_negative_jump", witness := b }
  else
    .error { stage := .seed, blockId := n, constraint := "inner_index_bound", witness := cur }

theorem checkSeedStep_sound {a : Nat → Nat} {n : Nat}
    (h : checkSeedStep a n = .ok ()) : Step a n := by
  unfold checkSeedStep at h
  dsimp only at h
  split at h
  · rename_i hcur
    split at h
    · rename_i hshift
      split at h
      · rename_i heq
        have heq' : a (n + 1) = a ((n + 1) - (1 + a (a n) * a (a n))) + 1 := by
          simpa [beq_iff_eq] using heq
        refine ⟨(n + 1) - (1 + a (a n) * a (a n)), ?_, ?_⟩
        · have hsq : a (a n) ^ 2 = a (a n) * a (a n) := Nat.pow_two _
          rw [hsq]
          omega
        · exact heq'
      · cases h
    · cases h
  · cases h

/-- Binary-split range checker so recursion depth is O(log span), staying well under `maxRecDepth`. -/
def checkSeedRange (a : Nat → Nat) (lo span : Nat) : Except CheckError Unit :=
  if span = 0 then .ok ()
  else if span = 1 then checkSeedStep a lo
  else
    let mid := span / 2
    match checkSeedRange a lo mid with
    | .error e => .error e
    | .ok () => checkSeedRange a (lo + mid) (span - mid)
termination_by span

theorem checkSeedRange_sound {a : Nat → Nat} : ∀ (lo span : Nat),
    checkSeedRange a lo span = .ok () → ∀ n, lo ≤ n → n < lo + span → Step a n
  | lo, span, h, n, hlo, hhi => by
    unfold checkSeedRange at h
    split at h
    · omega
    · split at h
      · rename_i hs
        have hn : n = lo := by omega
        subst hn
        exact checkSeedStep_sound h
      · dsimp only at h
        cases hleft : checkSeedRange a lo (span / 2) with
        | error e => rw [hleft] at h; cases h
        | ok _ =>
          rw [hleft] at h
          by_cases hlt : n < lo + span / 2
          · exact checkSeedRange_sound lo (span / 2) hleft n hlo hlt
          · exact checkSeedRange_sound (lo + span / 2) (span - span / 2) h n (by omega) (by omega)
termination_by _ span => span

/-- Chunk-linking lemma: glue two contiguous verified step intervals `[lo, mid)` and `[mid, hi)`. -/
theorem steps_link {a : Nat → Nat} {lo mid hi : Nat}
    (h1 : ∀ n, lo ≤ n → n < mid → Step a n)
    (h2 : ∀ n, mid ≤ n → n < hi → Step a n) :
    ∀ n, lo ≤ n → n < hi → Step a n := by
  intro n hlo hhi
  by_cases hlt : n < mid
  · exact h1 n hlo hlt
  · exact h2 n (Nat.le_of_not_lt hlt) hhi

/-- Derive `Core.Prefix a S` from `a 0 = 0` and all steps `0 ≤ n < S`. -/
theorem prefix_of_init_and_steps {a : Nat → Nat} {S : Nat}
    (h0 : checkSeedInit a = .ok ())
    (hsteps : ∀ n, 0 ≤ n → n < S → Step a n) :
    Prefix a S := by
  unfold checkSeedInit at h0
  split at h0
  · rename_i heq
    have ha0 : a 0 = 0 := by simpa [beq_iff_eq] using heq
    exact ⟨ha0, fun n hn => hsteps n (Nat.zero_le n) hn⟩
  · cases h0

/-! ### 3. Untrusted Summary Computation + Verified Checking (`first`, `lastLe`) -/

def buildVisits (a : Nat → Nat) (S : Nat) : Array Nat × Array Nat := Id.run do
  let mut first : Array Nat := #[]
  let mut last : Array Nat := #[]
  for t in [0 : S + 1] do
    let v := a t
    if v == first.size then
      first := first.push t
      last := last.push t
    else if v < first.size then
      last := last.set! v t
  let mut lastLe : Array Nat := Array.mkEmpty last.size
  let mut mx := 0
  for idx in [0 : last.size] do
    let val := last[idx]!
    if val > mx then mx := val
    lastLe := lastLe.push mx
  return (first, lastLe)

def checkMonotoneArray (arr : Array Nat) (lo span : Nat) (tag : String) : Except CheckError Unit :=
  if span = 0 then .ok ()
  else if span = 1 then
    if lo + 1 < arr.size then
      if arr[lo]! ≤ arr[lo + 1]! then .ok ()
      else .error { stage := .summary, blockId := lo, constraint := tag, witness := arr[lo]! }
    else .ok ()
  else
    let mid := span / 2
    match checkMonotoneArray arr lo mid tag with
    | .error e => .error e
    | .ok () => checkMonotoneArray arr (lo + mid) (span - mid) tag
termination_by span

theorem checkMonotoneArray_sound (arr : Array Nat) (tag : String) :
    ∀ (lo span : Nat), checkMonotoneArray arr lo span tag = .ok () →
      ∀ i, lo ≤ i → i < lo + span → i + 1 < arr.size → arr[i]! ≤ arr[i + 1]!
  | lo, span, h, i, hlo, hhi, hsz => by
    unfold checkMonotoneArray at h
    split at h
    · omega
    · split at h
      · rename_i hs
        have hi : i = lo := by omega
        subst hi
        split at h
        · split at h
          · assumption
          · cases h
        · omega
      · dsimp only at h
        cases hleft : checkMonotoneArray arr lo (span / 2) tag with
        | error e => rw [hleft] at h; cases h
        | ok _ =>
          rw [hleft] at h
          by_cases hlt : i < lo + span / 2
          · exact checkMonotoneArray_sound arr tag lo (span / 2) hleft i hlo hlt hsz
          · exact checkMonotoneArray_sound arr tag (lo + span / 2) (span - span / 2) h i (by omega) (by omega) hsz
termination_by _ span => span

theorem monotone_of_adj {arr : Array Nat}
    (hadj : ∀ k, k + 1 < arr.size → arr[k]! ≤ arr[k + 1]!) :
    ∀ {i j : Nat}, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]! := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact Nat.le_refl _
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq; exact Nat.le_refl _
    · have hij' : i ≤ j := by omega
      have h1 := ih hij' (by omega)
      have h2 := hadj j hj
      exact Nat.le_trans h1 h2

def checkVisitsEntries (a : Nat → Nat) (first lastLe : Array Nat) (lo span : Nat) :
    Except CheckError Unit :=
  if span = 0 then .ok ()
  else if span = 1 then
    let v := a lo
    if v < first.size then
      if first[v]! ≤ lo && lo ≤ lastLe[v]! then .ok ()
      else .error { stage := .summary, blockId := lo, constraint := "visit_bounds", witness := v }
    else
      .error { stage := .summary, blockId := lo, constraint := "missing_depth_slot", witness := v }
  else
    let mid := span / 2
    match checkVisitsEntries a first lastLe lo mid with
    | .error e => .error e
    | .ok () => checkVisitsEntries a first lastLe (lo + mid) (span - mid)
termination_by span

theorem checkVisitsEntries_sound (a : Nat → Nat) (first lastLe : Array Nat) :
    ∀ (lo span : Nat), checkVisitsEntries a first lastLe lo span = .ok () →
      ∀ i, lo ≤ i → i < lo + span →
        a i < first.size ∧ first[a i]! ≤ i ∧ i ≤ lastLe[a i]!
  | lo, span, h, i, hlo, hhi => by
    unfold checkVisitsEntries at h
    split at h
    · omega
    · split at h
      · rename_i hs
        have hi : i = lo := by omega
        subst hi
        dsimp only at h
        split at h
        · rename_i hv
          split at h
          · rename_i hbounds
            have hb : first[a i]! ≤ i ∧ i ≤ lastLe[a i]! := by
              simpa [Bool.and_eq_true, decide_eq_true_eq] using hbounds
            exact ⟨hv, hb.1, hb.2⟩
          · cases h
        · cases h
      · dsimp only at h
        cases hleft : checkVisitsEntries a first lastLe lo (span / 2) with
        | error e => rw [hleft] at h; cases h
        | ok _ =>
          rw [hleft] at h
          by_cases hlt : i < lo + span / 2
          · exact checkVisitsEntries_sound a first lastLe lo (span / 2) hleft i hlo hlt
          · exact checkVisitsEntries_sound a first lastLe (lo + span / 2) (span - span / 2) h i (by omega) (by omega)
termination_by _ span => span

def checkVisits (a : Nat → Nat) (S : Nat) (first lastLe : Array Nat) : Except CheckError Unit := do
  if first.size == 0 || lastLe.size != first.size then
    throw { stage := .summary, blockId := 0, constraint := "summary_size", witness := first.size }
  if first[0]! != 0 then
    throw { stage := .summary, blockId := 0, constraint := "first_zero", witness := first[0]! }
  checkMonotoneArray first 0 first.size "first_monotone"
  checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone"
  checkVisitsEntries a first lastLe 0 (S + 1)

/-! ### 4. Verified Binary Search on `first` / `lastLe` -/

def bisectLeftAux (arr : Array Nat) (t lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if arr[mid]! < t then
      bisectLeftAux arr t (mid + 1) hi
    else
      bisectLeftAux arr t lo mid
  else lo
termination_by hi - lo

def bisectLeft (arr : Array Nat) (t : Nat) : Nat :=
  bisectLeftAux arr t 0 arr.size

theorem bisectLeftAux_spec (arr : Array Nat) (t : Nat)
    (hmono : ∀ {i j : Nat}, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]!) :
    ∀ lo hi, lo ≤ hi → hi ≤ arr.size →
      (∀ j < lo, arr[j]! < t) →
      (∀ j, hi ≤ j → j < arr.size → t ≤ arr[j]!) →
      bisectLeftAux arr t lo hi ≤ arr.size ∧
      (∀ j < bisectLeftAux arr t lo hi, arr[j]! < t) ∧
      (∀ j, bisectLeftAux arr t lo hi ≤ j → j < arr.size → t ≤ arr[j]!)
  | lo, hi, hle, hsz, hlo, hhi => by
    unfold bisectLeftAux
    split
    · rename_i hlt
      dsimp only
      let mid := (lo + hi) / 2
      have hmid_ge : lo ≤ mid := by omega
      have hmid_lt : mid < hi := by omega
      have hmid_sz : mid < arr.size := by omega
      split
      · rename_i hcmp
        apply bisectLeftAux_spec arr t hmono (mid + 1) hi (by omega) hsz
        · intro j hj
          have hjm : j ≤ mid := by omega
          have h1 := hmono hjm hmid_sz
          dsimp only [mid] at h1 hcmp
          omega
        · exact hhi
      · rename_i hcmp
        apply bisectLeftAux_spec arr t hmono lo mid hmid_ge (by omega) hlo
        · intro j hj1 hj2
          have hmj : mid ≤ j := hj1
          have h1 := hmono hmj hj2
          dsimp only [mid] at h1 hcmp
          omega
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨hsz, hlo, hhi⟩
termination_by lo hi => hi - lo

theorem bisectLeft_spec {arr : Array Nat} (t : Nat)
    (hmono : ∀ {i j : Nat}, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]!) :
    bisectLeft arr t ≤ arr.size ∧
    (∀ j < bisectLeft arr t, arr[j]! < t) ∧
    (∀ j, bisectLeft arr t ≤ j → j < arr.size → t ≤ arr[j]!) :=
  bisectLeftAux_spec arr t hmono 0 arr.size (Nat.zero_le _) (Nat.le_refl _)
    (fun _ h => by omega) (fun _ _ h2 => by omega)

def bisectRightAux (arr : Array Nat) (t lo hi : Nat) : Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    if arr[mid]! ≤ t then
      bisectRightAux arr t (mid + 1) hi
    else
      bisectRightAux arr t lo mid
  else lo
termination_by hi - lo

def bisectRight (arr : Array Nat) (t : Nat) : Nat :=
  bisectRightAux arr t 0 arr.size

theorem bisectRightAux_spec (arr : Array Nat) (t : Nat)
    (hmono : ∀ {i j : Nat}, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]!) :
    ∀ lo hi, lo ≤ hi → hi ≤ arr.size →
      (∀ j < lo, arr[j]! ≤ t) →
      (∀ j, hi ≤ j → j < arr.size → t < arr[j]!) →
      bisectRightAux arr t lo hi ≤ arr.size ∧
      (∀ j < bisectRightAux arr t lo hi, arr[j]! ≤ t) ∧
      (∀ j, bisectRightAux arr t lo hi ≤ j → j < arr.size → t < arr[j]!)
  | lo, hi, hle, hsz, hlo, hhi => by
    unfold bisectRightAux
    split
    · rename_i hlt
      dsimp only
      let mid := (lo + hi) / 2
      have hmid_ge : lo ≤ mid := by omega
      have hmid_lt : mid < hi := by omega
      have hmid_sz : mid < arr.size := by omega
      split
      · rename_i hcmp
        apply bisectRightAux_spec arr t hmono (mid + 1) hi (by omega) hsz
        · intro j hj
          have hjm : j ≤ mid := by omega
          have h1 := hmono hjm hmid_sz
          dsimp only [mid] at h1 hcmp
          omega
        · exact hhi
      · rename_i hcmp
        apply bisectRightAux_spec arr t hmono lo mid hmid_ge (by omega) hlo
        · intro j hj1 hj2
          have hmj : mid ≤ j := hj1
          have h1 := hmono hmj hj2
          dsimp only [mid] at h1 hcmp
          omega
    · have heq : lo = hi := by omega
      subst heq
      exact ⟨hsz, hlo, hhi⟩
termination_by lo hi => hi - lo

theorem bisectRight_spec {arr : Array Nat} (t : Nat)
    (hmono : ∀ {i j : Nat}, i ≤ j → j < arr.size → arr[i]! ≤ arr[j]!) :
    bisectRight arr t ≤ arr.size ∧
    (∀ j < bisectRight arr t, arr[j]! ≤ t) ∧
    (∀ j, bisectRight arr t ≤ j → j < arr.size → t < arr[j]!) :=
  bisectRightAux_spec arr t hmono 0 arr.size (Nat.zero_le _) (Nat.le_refl _)
    (fun _ h => by omega) (fun _ _ h2 => by omega)

/-! ### 5. Polygon Validation, Evaluation, and Affine-Difference Walk -/

def buildSegments (S target maxSeedHeight seedEndVal : Nat) (knots : Array Knot) :
    Except CheckError (Array Segment) := do
  if knots.size < 2 then
    throw { stage := .polygon, blockId := 0, constraint := "target_not_covered", witness := knots.size }
  let k0 := knots[0]!
  let kLast := knots[knots.size - 1]!
  let kPrev := knots[knots.size - 2]!
  if k0.x != S then
    throw { stage := .polygon, blockId := 0, constraint := "bad_seed_junction_x", witness := k0.x }
  if !(kPrev.x < target) then
    throw { stage := .polygon, blockId := knots.size - 2, constraint := "extra_blocks_after_target", witness := kPrev.x }
  if !(target ≤ kLast.x) then
    throw { stage := .polygon, blockId := knots.size - 1, constraint := "target_not_covered", witness := kLast.x }
  if k0.g < 0 || k0.f < 0 || k0.g > k0.f then
    throw { stage := .polygon, blockId := 0, constraint := "crossed_or_negative_bounds", witness := 0 }
  let gStart := k0.g.toNat
  let fStart := k0.f.toNat
  if gStart % SCALE != 0 || fStart % SCALE != 0 then
    throw { stage := .polygon, blockId := 0, constraint := "junction_not_integral", witness := 0 }
  if !(gStart ≤ seedEndVal * SCALE) || !(maxSeedHeight * SCALE ≤ fStart) then
    throw { stage := .polygon, blockId := 0, constraint := "seed_junction_bounds", witness := seedEndVal }
  let mut segs : Array Segment := Array.mkEmpty (knots.size - 1)
  for j in [0 : knots.size - 1] do
    let a := knots[j]!
    let b := knots[j + 1]!
    if !(a.x < b.x) then
      throw { stage := .polygon, blockId := j, constraint := "non_positive_block_length", witness := b.x }
    if b.g < 0 || b.f < 0 || b.g > b.f then
      throw { stage := .polygon, blockId := j, constraint := "crossed_or_negative_bounds", witness := b.x }
    let len := b.x - a.x
    let dg := b.g - a.g
    let df := b.f - a.f
    if dg ≤ 0 || dg % (len : Int) != 0 then
      throw { stage := .polygon, blockId := j, constraint := "indivisible_or_nonpos_slope_G", witness := b.x }
    if df ≤ 0 || df % (len : Int) != 0 then
      throw { stage := .polygon, blockId := j, constraint := "indivisible_or_nonpos_slope_F", witness := b.x }
    segs := segs.push {
      leftX := a.x
      rightX := b.x
      g0 := a.g.toNat
      f0 := a.f.toNat
      slopeG := dg.toNat / len
      slopeF := df.toNat / len
    }
  return segs

/-- Validated segment chain invariant. -/
def ValidSegs (S target maxSeedHeight seedEndVal : Nat) (segs : Array Segment) : Prop :=
  segs.size ≥ 1 ∧
  segs[0]!.leftX = S ∧
  segs[0]!.g0 ≤ seedEndVal * SCALE ∧
  maxSeedHeight * SCALE ≤ segs[0]!.f0 ∧
  segs[segs.size - 1]!.leftX < target ∧
  target ≤ segs[segs.size - 1]!.rightX ∧
  (∀ j, j < segs.size →
    segs[j]!.leftX < segs[j]!.rightX ∧
    segs[j]!.slopeG > 0 ∧ segs[j]!.slopeF > 0 ∧
    segs[j]!.g0 ≤ segs[j]!.f0 ∧
    segs[j]!.g0 + (segs[j]!.rightX - segs[j]!.leftX) * segs[j]!.slopeG ≤
      segs[j]!.f0 + (segs[j]!.rightX - segs[j]!.leftX) * segs[j]!.slopeF) ∧
  (∀ j, j + 1 < segs.size →
    segs[j]!.rightX = segs[j + 1]!.leftX ∧
    segs[j]!.g0 + (segs[j]!.rightX - segs[j]!.leftX) * segs[j]!.slopeG = segs[j + 1]!.g0 ∧
    segs[j]!.f0 + (segs[j]!.rightX - segs[j]!.leftX) * segs[j]!.slopeF = segs[j + 1]!.f0)

def checkSegs (S target maxSeedHeight seedEndVal : Nat) (segs : Array Segment) : Bool :=
  if _hsz : segs.size ≥ 1 then
    segs[0]!.leftX == S &&
    segs[0]!.g0 ≤ seedEndVal * SCALE &&
    maxSeedHeight * SCALE ≤ segs[0]!.f0 &&
    segs[segs.size - 1]!.leftX < target &&
    target ≤ segs[segs.size - 1]!.rightX &&
    (List.range segs.size).all (fun j =>
      let sg := segs[j]!
      sg.leftX < sg.rightX &&
      sg.slopeG > 0 && sg.slopeF > 0 &&
      sg.g0 ≤ sg.f0 &&
      sg.g0 + (sg.rightX - sg.leftX) * sg.slopeG ≤ sg.f0 + (sg.rightX - sg.leftX) * sg.slopeF) &&
    (List.range (segs.size - 1)).all (fun j =>
      let s0 := segs[j]!
      let s1 := segs[j + 1]!
      s0.rightX == s1.leftX &&
      s0.g0 + (s0.rightX - s0.leftX) * s0.slopeG == s1.g0 &&
      s0.f0 + (s0.rightX - s0.leftX) * s0.slopeF == s1.f0)
  else false

theorem checkSegs_sound {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (h : checkSegs S target maxSeedHeight seedEndVal segs = true) :
    ValidSegs S target maxSeedHeight seedEndVal segs := by
  unfold checkSegs at h
  by_cases hsz : segs.size ≥ 1
  · rw [dif_pos hsz] at h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    refine ⟨hsz, h1, h2, h3, h4, h5, ?_, ?_⟩
    · intro j hj
      have hj' := h6 j hj
      exact ⟨hj'.1.1.1.1, hj'.1.1.1.2, hj'.1.1.2, hj'.1.2, hj'.2⟩
    · intro j hj
      have hj' := h7 j (by omega)
      exact ⟨hj'.1.1, hj'.1.2, hj'.2⟩
  · rw [dif_neg hsz] at h
    cases h

def findSegBinAux (segs : Array Segment) (t lo hi : Nat) : Option Nat :=
  if h : lo < hi then
    let mid := (lo + hi) / 2
    let sg := segs[mid]!
    if t < sg.leftX then
      findSegBinAux segs t lo mid
    else if sg.rightX < t then
      findSegBinAux segs t (mid + 1) hi
    else
      some mid
  else none
termination_by hi - lo

def findSeg (segs : Array Segment) (t : Nat) : Option Nat :=
  match findSegBinAux segs t 0 segs.size with
  | some k =>
    if k < segs.size && segs[k]!.leftX ≤ t && t ≤ segs[k]!.rightX then some k else none
  | none => none

theorem findSeg_spec {segs : Array Segment} {t k : Nat} (h : findSeg segs t = some k) :
    k < segs.size ∧ segs[k]!.leftX ≤ t ∧ t ≤ segs[k]!.rightX := by
  unfold findSeg at h
  cases hf : findSegBinAux segs t 0 segs.size with
  | none => simp [hf] at h
  | some m =>
    simp only [hf] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hc
    · cases h

def evalSegSide (side : Bool) (sg : Segment) (t : Nat) : Nat :=
  if side then sg.f0 + (t - sg.leftX) * sg.slopeF
  else sg.g0 + (t - sg.leftX) * sg.slopeG

def evalPoly (side : Bool) (segs : Array Segment) (t : Nat) : Nat :=
  match findSeg segs t with
  | some k => evalSegSide side segs[k]! t
  | none => 0

/-! ### 6. Algebraic Soundness Lemmas for `ValidSegs` -/

section PolyTheory

variable {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}

theorem valid_left_lt_right (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    {j : Nat} (hj : j < segs.size) : segs[j]!.leftX < segs[j]!.rightX :=
  (hv.2.2.2.2.2.2.1 j hj).1

theorem valid_chain_le (hv : ValidSegs S target maxSeedHeight seedEndVal segs) :
    ∀ {i j : Nat}, i ≤ j → j < segs.size →
      segs[i]!.leftX ≤ segs[j]!.leftX ∧
      (i < j → segs[i]!.rightX ≤ segs[j]!.leftX) := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this
    exact ⟨Nat.le_refl _, fun h => by omega⟩
  | succ j ih =>
    by_cases heq : i = j + 1
    · subst heq
      exact ⟨Nat.le_refl _, fun h => by omega⟩
    · have hij' : i ≤ j := by omega
      obtain ⟨hL, hRL⟩ := ih hij' (by omega)
      have hlink := (hv.2.2.2.2.2.2.2 j (by omega)).1
      have hlt := valid_left_lt_right hv (by omega : j < segs.size)
      refine ⟨?_, ?_⟩
      · omega
      · intro _
        by_cases heq2 : i = j
        · subst heq2; exact Nat.le_of_eq hlink
        · have := hRL (by omega)
          omega

theorem evalSegSide_adj (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) {j : Nat} (hj : j + 1 < segs.size) :
    evalSegSide side segs[j]! segs[j]!.rightX = evalSegSide side segs[j + 1]! segs[j + 1]!.leftX := by
  obtain ⟨hx, hg, hf⟩ := hv.2.2.2.2.2.2.2 j hj
  unfold evalSegSide
  rw [hx, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  rw [← hx]
  cases side
  · simpa using hg
  · simpa using hf

private theorem evalSegSide_unique_lt (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) {k1 k2 t : Nat} (hlt : k1 < k2)
    (hk1 : k1 < segs.size) (_ht1a : segs[k1]!.leftX ≤ t) (ht1b : t ≤ segs[k1]!.rightX)
    (hk2 : k2 < segs.size) (ht2a : segs[k2]!.leftX ≤ t) (_ht2b : t ≤ segs[k2]!.rightX) :
    evalSegSide side segs[k1]! t = evalSegSide side segs[k2]! t := by
  have hk1s : k1 + 1 < segs.size := by omega
  have hrl := (valid_chain_le hv (by omega : k1 + 1 ≤ k2) hk2).1
  have hlink := (hv.2.2.2.2.2.2.2 k1 hk1s).1
  have hteq : t = segs[k1]!.rightX := by omega
  have hk2_eq : k2 = k1 + 1 := by
    cases Nat.eq_or_lt_of_le (by omega : k1 + 1 ≤ k2) with
    | inl h => exact h.symm
    | inr hlt2 =>
      have hgt := (valid_chain_le hv (by omega : k1 + 1 ≤ k2) hk2).2 hlt2
      have hlt1 := valid_left_lt_right hv hk1s
      omega
  subst hk2_eq
  rw [hteq]
  have h1 := evalSegSide_adj hv side hk1s
  rw [← hlink] at h1
  exact h1

theorem evalSegSide_unique (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) {k1 k2 t : Nat}
    (hk1 : k1 < segs.size) (ht1a : segs[k1]!.leftX ≤ t) (ht1b : t ≤ segs[k1]!.rightX)
    (hk2 : k2 < segs.size) (ht2a : segs[k2]!.leftX ≤ t) (ht2b : t ≤ segs[k2]!.rightX) :
    evalSegSide side segs[k1]! t = evalSegSide side segs[k2]! t := by
  cases Nat.lt_trichotomy k1 k2 with
  | inl hlt => exact evalSegSide_unique_lt hv side hlt hk1 ht1a ht1b hk2 ht2a ht2b
  | inr h =>
    cases h with
    | inl heq => subst heq; rfl
    | inr hgt => exact (evalSegSide_unique_lt hv side hgt hk2 ht2a ht2b hk1 ht1a ht1b).symm

theorem exists_seg_of_bounds (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    {t : Nat} (hlo : segs[0]!.leftX ≤ t) (hhi : t ≤ segs[segs.size - 1]!.rightX) :
    ∃ k, k < segs.size ∧ segs[k]!.leftX ≤ t ∧ t ≤ segs[k]!.rightX := by
  have hsz := hv.1
  suffices h : ∀ m, m < segs.size → t ≤ segs[m]!.rightX →
      ∃ k, k ≤ m ∧ segs[k]!.leftX ≤ t ∧ t ≤ segs[k]!.rightX by
    obtain ⟨k, hk, h1, h2⟩ := h (segs.size - 1) (by omega) hhi
    exact ⟨k, by omega, h1, h2⟩
  intro m
  induction m with
  | zero =>
    intro _ htm
    exact ⟨0, Nat.le_refl 0, hlo, htm⟩
  | succ m ih =>
    intro hm htm
    by_cases hle : t ≤ segs[m]!.rightX
    · obtain ⟨k, hk, h1, h2⟩ := ih (by omega) hle
      exact ⟨k, by omega, h1, h2⟩
    · have hlink := (hv.2.2.2.2.2.2.2 m hm).1
      exact ⟨m + 1, Nat.le_refl _, by omega, htm⟩

private theorem findSegBinAux_complete
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs) (t : Nat) :
    ∀ lo hi, lo < hi → hi ≤ segs.size →
      segs[lo]!.leftX ≤ t → t ≤ segs[hi - 1]!.rightX →
      ∃ k, findSegBinAux segs t lo hi = some k ∧ k < segs.size ∧ segs[k]!.leftX ≤ t ∧ t ≤ segs[k]!.rightX
  | lo, hi, hlt, hhi_sz, hL, hR => by
    unfold findSegBinAux
    rw [dif_pos hlt]
    dsimp only
    let mid := (lo + hi) / 2
    have hmid_ge : lo ≤ mid := by omega
    have hmid_lt : mid < hi := by omega
    have hmid_sz : mid < segs.size := by omega
    by_cases hleft : t < segs[mid]!.leftX
    · rw [if_pos hleft]
      have hmid_gt : lo < mid := by
        cases Nat.lt_or_ge lo mid with
        | inl h => exact h
        | inr h =>
          have : mid = lo := by omega
          rw [this] at hleft
          omega
      have hm1_link : segs[mid - 1]!.rightX = segs[mid]!.leftX := by
        have h := (hv.2.2.2.2.2.2.2 (mid - 1) (by omega)).1
        have hm1_eq : mid - 1 + 1 = mid := by omega
        rwa [hm1_eq] at h
      exact findSegBinAux_complete hv t lo mid hmid_gt (by omega) hL (by omega)
    · rw [if_neg hleft]
      by_cases hright : segs[mid]!.rightX < t
      · rw [if_pos hright]
        have hmid1_lt : mid + 1 < hi := by
          cases Nat.lt_or_ge (mid + 1) hi with
          | inl h => exact h
          | inr h =>
            have : mid = hi - 1 := by omega
            rw [this] at hright
            omega
        have hm_link : segs[mid]!.rightX = segs[mid + 1]!.leftX :=
          (hv.2.2.2.2.2.2.2 mid (by omega)).1
        exact findSegBinAux_complete hv t (mid + 1) hi hmid1_lt hhi_sz (by omega) hR
      · rw [if_neg hright]
        exact ⟨mid, rfl, hmid_sz, by omega, by omega⟩
termination_by lo hi => hi - lo

theorem evalPoly_eq_evalSegSide (hv : ValidSegs S target maxSeedHeight seedEndVal segs) (side : Bool)
    {k t : Nat} (hk : k < segs.size) (ht1 : segs[k]!.leftX ≤ t) (ht2 : t ≤ segs[k]!.rightX) :
    evalPoly side segs t = evalSegSide side segs[k]! t := by
  have hlo : segs[0]!.leftX ≤ t := by
    have := (valid_chain_le hv (Nat.zero_le k) hk).1
    omega
  have hhi : t ≤ segs[segs.size - 1]!.rightX := by
    by_cases heq : k = segs.size - 1
    · subst heq; exact ht2
    · have h1 := (valid_chain_le hv (by omega : k ≤ segs.size - 1) (by omega)).2 (by omega)
      have h2 := valid_left_lt_right hv (by omega : segs.size - 1 < segs.size)
      omega
  obtain ⟨m, hm_bin, hm_sz, hm1, hm2⟩ :=
    findSegBinAux_complete hv t 0 segs.size hv.1 (Nat.le_refl _) hlo hhi
  have hfind : findSeg segs t = some m := by
    unfold findSeg
    rw [hm_bin]
    have hb : (m < segs.size && segs[m]!.leftX ≤ t && t ≤ segs[m]!.rightX) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨⟨hm_sz, hm1⟩, hm2⟩
    simp [hb]
  unfold evalPoly
  rw [hfind]
  exact evalSegSide_unique hv side hm_sz hm1 hm2 hk ht1 ht2

theorem evalPoly_mono (hv : ValidSegs S target maxSeedHeight seedEndVal segs) (side : Bool)
    {t1 t2 : Nat} (hlo : S ≤ t1) (hle : t1 ≤ t2) (hhi : t2 ≤ segs[segs.size - 1]!.rightX) :
    evalPoly side segs t1 ≤ evalPoly side segs t2 := by
  have hlo' : segs[0]!.leftX ≤ t1 := by rw [hv.2.1]; exact hlo
  have hhi1 : t1 ≤ segs[segs.size - 1]!.rightX := Nat.le_trans hle hhi
  obtain ⟨k1, hk1, h1a, h1b⟩ := exists_seg_of_bounds hv hlo' hhi1
  obtain ⟨k2, hk2, h2a, h2b⟩ := exists_seg_of_bounds hv (Nat.le_trans hlo' hle) hhi
  rw [evalPoly_eq_evalSegSide hv side hk1 h1a h1b, evalPoly_eq_evalSegSide hv side hk2 h2a h2b]
  cases Nat.lt_trichotomy k1 k2 with
  | inr h =>
    cases h with
    | inl hkeq =>
      subst hkeq
      unfold evalSegSide
      cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have := Nat.mul_le_mul_right segs[k1]!.slopeG (by omega : t1 - segs[k1]!.leftX ≤ t2 - segs[k1]!.leftX)
        omega
      · have := Nat.mul_le_mul_right segs[k1]!.slopeF (by omega : t1 - segs[k1]!.leftX ≤ t2 - segs[k1]!.leftX)
        omega
    | inr hgt =>
      have hrl := (valid_chain_le hv (by omega : k2 ≤ k1) hk1).2 hgt
      have heq : t1 = t2 := by omega
      subst heq
      exact Nat.le_of_eq (evalSegSide_unique hv side hk1 h1a h1b hk2 h2a h2b)
  | inl hlt =>
    suffices hstep : ∀ d, ∀ j, j + d + 1 < segs.size →
        evalSegSide side segs[j]! segs[j]!.rightX ≤ evalSegSide side segs[j + d + 1]! segs[j + d + 1]!.leftX by
      have h1 : evalSegSide side segs[k1]! t1 ≤ evalSegSide side segs[k1]! segs[k1]!.rightX := by
        unfold evalSegSide
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have := Nat.mul_le_mul_right segs[k1]!.slopeG (by omega : t1 - segs[k1]!.leftX ≤ segs[k1]!.rightX - segs[k1]!.leftX)
          omega
        · have := Nat.mul_le_mul_right segs[k1]!.slopeF (by omega : t1 - segs[k1]!.leftX ≤ segs[k1]!.rightX - segs[k1]!.leftX)
          omega
      have h2 := hstep (k2 - k1 - 1) k1 (by omega)
      have hk_eq : k1 + (k2 - k1 - 1) + 1 = k2 := by omega
      rw [hk_eq] at h2
      have h3 : evalSegSide side segs[k2]! segs[k2]!.leftX ≤ evalSegSide side segs[k2]! t2 := by
        unfold evalSegSide
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero] <;> exact Nat.le_add_right _ _
      exact Nat.le_trans h1 (Nat.le_trans h2 h3)
    intro d
    induction d with
    | zero =>
      intro j hj
      exact Nat.le_of_eq (evalSegSide_adj hv side hj)
    | succ d ih =>
      intro j hj
      have hjd : j + d + 1 < segs.size := by omega
      have hseg : evalSegSide side segs[j + d + 1]! segs[j + d + 1]!.leftX ≤
          evalSegSide side segs[j + d + 1]! segs[j + d + 1]!.rightX := by
        unfold evalSegSide
        cases side <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_self, Nat.zero_mul, Nat.add_zero] <;> exact Nat.le_add_right _ _
      have hprev := ih j hjd
      have hidx1 : j + (d + 1) + 1 = (j + d + 1) + 1 := by omega
      rw [hidx1, ← evalSegSide_adj hv side (by omega : (j + d + 1) + 1 < segs.size)]
      exact Nat.le_trans hprev hseg

/-- Pure integer affine endpoint bound lemma (zero Mathlib). -/
theorem affine_endpoints_upper {a0 b0 m1 m2 d u C : Nat} (hd : d > 0) (hu : u ≤ d)
    (h0 : a0 ≤ b0 + C)
    (h1 : a0 + d * m1 ≤ b0 + d * m2 + C) :
    a0 + u * m1 ≤ b0 + u * m2 + C := by
  let v : Nat := d - u
  have hi0 : (a0 : Int) ≤ (b0 : Int) + (C : Int) := by omega
  have hi1 : (a0 : Int) + (d : Int) * (m1 : Int) ≤ (b0 : Int) + (d : Int) * (m2 : Int) + (C : Int) := by omega
  have hv0 : (0 : Int) ≤ (v : Int) := Int.natCast_nonneg v
  have hu0 : (0 : Int) ≤ (u : Int) := Int.natCast_nonneg u
  have hmul0 : (v : Int) * (a0 : Int) ≤ (v : Int) * ((b0 : Int) + (C : Int)) :=
    Int.mul_le_mul_of_nonneg_left hi0 hv0
  have hmul1 : (u : Int) * ((a0 : Int) + (d : Int) * (m1 : Int)) ≤
      (u : Int) * ((b0 : Int) + (d : Int) * (m2 : Int) + (C : Int)) :=
    Int.mul_le_mul_of_nonneg_left hi1 hu0
  have hcomb : (d : Int) * ((a0 : Int) + (u : Int) * (m1 : Int)) ≤
      (d : Int) * ((b0 : Int) + (u : Int) * (m2 : Int) + (C : Int)) := by
    have hd_eq : (d : Int) = (u : Int) + (v : Int) := by omega
    have hL : (d : Int) * ((a0 : Int) + (u : Int) * (m1 : Int)) =
        (v : Int) * (a0 : Int) + (u : Int) * ((a0 : Int) + (d : Int) * (m1 : Int)) := by
      rw [hd_eq]
      simp [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    have hR : (d : Int) * ((b0 : Int) + (u : Int) * (m2 : Int) + (C : Int)) =
        (v : Int) * ((b0 : Int) + (C : Int)) +
          (u : Int) * ((b0 : Int) + (d : Int) * (m2 : Int) + (C : Int)) := by
      rw [hd_eq]
      simp [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    omega
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hfinal := Int.le_of_mul_le_mul_left hcomb hd_pos
  omega

theorem affine_endpoints_lower {a0 b0 m1 m2 d u C : Nat} (hd : d > 0) (hu : u ≤ d)
    (h0 : b0 + C ≤ a0)
    (h1 : b0 + d * m2 + C ≤ a0 + d * m1) :
    b0 + u * m2 + C ≤ a0 + u * m1 := by
  let v : Nat := d - u
  have hi0 : (b0 : Int) + (C : Int) ≤ (a0 : Int) := by omega
  have hi1 : (b0 : Int) + (d : Int) * (m2 : Int) + (C : Int) ≤ (a0 : Int) + (d : Int) * (m1 : Int) := by omega
  have hv0 : (0 : Int) ≤ (v : Int) := Int.natCast_nonneg v
  have hu0 : (0 : Int) ≤ (u : Int) := Int.natCast_nonneg u
  have hmul0 : (v : Int) * ((b0 : Int) + (C : Int)) ≤ (v : Int) * (a0 : Int) :=
    Int.mul_le_mul_of_nonneg_left hi0 hv0
  have hmul1 : (u : Int) * ((b0 : Int) + (d : Int) * (m2 : Int) + (C : Int)) ≤
      (u : Int) * ((a0 : Int) + (d : Int) * (m1 : Int)) :=
    Int.mul_le_mul_of_nonneg_left hi1 hu0
  have hcomb : (d : Int) * ((b0 : Int) + (u : Int) * (m2 : Int) + (C : Int)) ≤
      (d : Int) * ((a0 : Int) + (u : Int) * (m1 : Int)) := by
    have hd_eq : (d : Int) = (u : Int) + (v : Int) := by omega
    have hL : (d : Int) * ((b0 : Int) + (u : Int) * (m2 : Int) + (C : Int)) =
        (v : Int) * ((b0 : Int) + (C : Int)) +
          (u : Int) * ((b0 : Int) + (d : Int) * (m2 : Int) + (C : Int)) := by
      rw [hd_eq]
      simp [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    have hR : (d : Int) * ((a0 : Int) + (u : Int) * (m1 : Int)) =
        (v : Int) * (a0 : Int) + (u : Int) * ((a0 : Int) + (d : Int) * (m1 : Int)) := by
      rw [hd_eq]
      simp [Int.add_mul, Int.mul_add, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]
      omega
    omega
  have hd_pos : (0 : Int) < (d : Int) := by omega
  have hfinal := Int.le_of_mul_le_mul_left hcomb hd_pos
  omega

end PolyTheory

/-! ### 7. Block Verification (`checkBlocks`) & Shift Walk -/

def lowValue (S : Nat) (lastLe : Array Nat) (segs : Array Segment) (t : Nat) : Nat :=
  if t ≤ S then min (bisectLeft lastLe t) (floorDiv segs[0]!.g0)
  else floorDiv (evalPoly false segs t)

def highValue (S : Nat) (first : Array Nat) (segs : Array Segment) (t : Nat) : Nat :=
  if t ≤ S then bisectRight first t - 1
  else ceilDiv (evalPoly true segs t)

def checkShiftAt (side : Bool) (segs : Array Segment) (shift t : Nat) : Bool :=
  if side then
    evalPoly true segs (t - shift) + SCALE ≤ evalPoly true segs t
  else
    evalPoly false segs t ≤ evalPoly false segs (t - shift) + SCALE

def checkShiftWalk (side : Bool) (segs : Array Segment) (blockId shift right k curT : Nat) :
    Except CheckError Unit :=
  if _h : k < segs.size then
    if !(checkShiftAt side segs shift curT) then
      .error {
        stage := .block
        blockId := blockId
        constraint := if side then "F_shift" else "G_shift"
        witness := curT
      }
    else
      let nextT := min right (segs[k]!.rightX + shift)
      if !(checkShiftAt side segs shift nextT) then
        .error {
          stage := .block
          blockId := blockId
          constraint := if side then "F_shift" else "G_shift"
          witness := nextT
        }
      else if nextT == right then
        .ok ()
      else
        checkShiftWalk side segs blockId shift right (k + 1) nextT
  else
    .error {
      stage := .block
      blockId := blockId
      constraint := "shift_walk_index_oob"
      witness := curT
    }
termination_by segs.size - k

def checkShiftSegment (side : Bool) (S : Nat) (first lastLe : Array Nat) (segs : Array Segment)
    (blockId left right shift : Nat) : Except CheckError Unit := do
  if left < S + shift then
    if side then
      if !(first.size ≤ ceilDiv (evalPoly true segs left)) then
        throw { stage := .block, blockId := blockId, constraint := "seed_junction_upper", witness := left }
    else
      let p0 := left - shift
      let seedMin := bisectLeft lastLe p0
      let boundary := min seedMin (floorDiv segs[0]!.g0)
      let endJunc := min right (S + shift - 1)
      if !(floorDiv (evalPoly false segs endJunc) ≤ boundary + 1) then
        throw { stage := .block, blockId := blockId, constraint := "seed_junction_lower", witness := endJunc }
  let begin := max left (S + shift)
  if begin ≤ right then
    let u0 := begin - shift
    match findSeg segs u0 with
    | none =>
      throw { stage := .block, blockId := blockId, constraint := "shift_find_seg", witness := u0 }
    | some k0 =>
      let kStart :=
        if begin < right && u0 == segs[k0]!.rightX then k0 + 1 else k0
      checkShiftWalk side segs blockId shift right kStart begin
  else
    .ok ()

def checkSingleBlock (S target : Nat) (first lastLe : Array Nat) (segs : Array Segment)
    (j : Nat) : Except CheckError Unit :=
  let seg := segs[j]!
  let s := seg.leftX
  let left := s + 1
  let right := min seg.rightX target
  let labelLo := floorDiv seg.g0
  let labelHi := ceilDiv (evalPoly true segs (right - 1))
  if !(labelLo ≤ labelHi && labelHi ≤ s) then
    .error { stage := .block, blockId := j, constraint := "inner_label", witness := labelHi }
  else
    let shortest := 1 + lowValue S lastLe segs labelLo ^ 2
    let longest := 1 + highValue S first segs labelHi ^ 2
    if !(1 ≤ shortest && shortest ≤ longest && longest ≤ left) then
      .error { stage := .block, blockId := j, constraint := "parent_domain", witness := longest }
    else
      match checkShiftSegment false S first lastLe segs j left right longest with
      | .error e => .error e
      | .ok () => checkShiftSegment true S first lastLe segs j left right shortest

def checkAllBlocks (S target : Nat) (first lastLe : Array Nat) (segs : Array Segment)
    (lo span : Nat) : Except CheckError Unit :=
  if span = 0 then .ok ()
  else if span = 1 then checkSingleBlock S target first lastLe segs lo
  else
    let mid := span / 2
    match checkAllBlocks S target first lastLe segs lo mid with
    | .error e => .error e
    | .ok () => checkAllBlocks S target first lastLe segs (lo + mid) (span - mid)
termination_by span

theorem checkAllBlocks_sound (S target : Nat) (first lastLe : Array Nat) (segs : Array Segment)
    (lo span : Nat) (h : checkAllBlocks S target first lastLe segs lo span = .ok ()) :
    ∀ j, lo ≤ j → j < lo + span → checkSingleBlock S target first lastLe segs j = .ok () := by
  intro j hlo hhi
  unfold checkAllBlocks at h
  split at h
  · omega
  · split at h
    · rename_i hs
      have hj : j = lo := by omega
      subst hj
      exact h
    · dsimp only at h
      cases hleft : checkAllBlocks S target first lastLe segs lo (span / 2) with
      | error e => rw [hleft] at h; cases h
      | ok _ =>
        rw [hleft] at h
        by_cases hlt : j < lo + span / 2
        · exact checkAllBlocks_sound S target first lastLe segs lo (span / 2) hleft j hlo hlt
        · exact checkAllBlocks_sound S target first lastLe segs (lo + span / 2) (span - span / 2) h j (by omega) (by omega)
termination_by span

/-! ### 8. Soundness of `checkShiftWalk`, `checkShiftSegment`, and `checkCertificate` -/

private theorem checkShiftWalk_sound_aux {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) (blockId shift right : Nat)
    (hblock : blockId < segs.size)
    (hright_le : right ≤ segs[blockId]!.rightX)
    (hright_tgt : right ≤ segs[segs.size - 1]!.rightX)
    (hshift_pos : shift ≥ 1) :
    ∀ d k curT,
      segs.size - k ≤ d →
      k < segs.size →
      S + shift ≤ curT →
      curT ≤ right →
      segs[blockId]!.leftX ≤ curT →
      segs[k]!.leftX ≤ curT - shift →
      (curT < right → curT - shift < segs[k]!.rightX) →
      (curT = right → curT - shift ≤ segs[k]!.rightX) →
      checkShiftWalk side segs blockId shift right k curT = .ok () →
      ∀ t, curT ≤ t → t ≤ right → checkShiftAt side segs shift t = true := by
  intro d
  induction d with
  | zero =>
    intro k _ hd hk
    omega
  | succ d ih =>
    intro k curT hd hk hcur_s hcur_r hcur_blk hkL hklt hkeq hw t ht1 ht2
    unfold checkShiftWalk at hw
    rw [dif_pos hk] at hw
    dsimp only at hw
    by_cases hbad1 : !(checkShiftAt side segs shift curT)
    · rw [if_pos hbad1] at hw; cases hw
    · rw [if_neg hbad1] at hw
      have hchk_cur : checkShiftAt side segs shift curT = true := by
        cases hcc : checkShiftAt side segs shift curT
        · exfalso; exact hbad1 (by simp [hcc])
        · rfl
      let nextT := min right (segs[k]!.rightX + shift)
      by_cases hbad2 : !(checkShiftAt side segs shift nextT)
      · dsimp only [nextT] at hbad2
        rw [if_pos hbad2] at hw; cases hw
      · dsimp only [nextT] at hbad2
        rw [if_neg hbad2] at hw
        have hchk_next : checkShiftAt side segs shift nextT = true := by
          cases hcn : checkShiftAt side segs shift nextT
          · exfalso; exact hbad2 (by dsimp only [nextT] at hcn; simp [hcn])
          · rfl
        have hk_le_right : curT - shift ≤ segs[k]!.rightX := by
          by_cases hcr : curT = right
          · exact hkeq hcr
          · exact Nat.le_of_lt (hklt (by omega))
        have hnext_ge : curT ≤ nextT := by
          dsimp only [nextT]
          exact Nat.le_min.mpr ⟨hcur_r, by omega⟩
        have hnext_le_r : nextT ≤ right := Nat.min_le_left _ _
        have hnext_le_seg : nextT - shift ≤ segs[k]!.rightX := by
          dsimp only [nextT]
          have := Nat.min_le_right right (segs[k]!.rightX + shift)
          omega
        have hseg_interval : ∀ x, curT ≤ x → x ≤ nextT →
            checkShiftAt side segs shift x = true := by
          intro x hx1 hx2
          by_cases hdn : curT = nextT
          · have : x = curT := by omega
            subst this; exact hchk_cur
          · let dist := nextT - curT
            let u := x - curT
            have hd_pos : dist > 0 := by omega
            have hu_le : u ≤ dist := by omega
            have hx_blk1 : segs[blockId]!.leftX ≤ curT := hcur_blk
            have hx_blk2 : nextT ≤ segs[blockId]!.rightX := Nat.le_trans hnext_le_r hright_le
            have hxu_1 : segs[k]!.leftX ≤ curT - shift := hkL
            have hxu_2 : nextT - shift ≤ segs[k]!.rightX := hnext_le_seg
            have hx_in_blk : segs[blockId]!.leftX ≤ x ∧ x ≤ segs[blockId]!.rightX := ⟨by omega, by omega⟩
            have hxu_in_k : segs[k]!.leftX ≤ x - shift ∧ x - shift ≤ segs[k]!.rightX := ⟨by omega, by omega⟩
            unfold checkShiftAt at hchk_cur hchk_next ⊢
            cases side
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk_cur hchk_next ⊢
              rw [evalPoly_eq_evalSegSide hv false hblock hx_blk1 (by omega)] at hchk_cur
              rw [evalPoly_eq_evalSegSide hv false hk hxu_1 hk_le_right] at hchk_cur
              rw [evalPoly_eq_evalSegSide hv false hblock (by omega) hx_blk2] at hchk_next
              rw [evalPoly_eq_evalSegSide hv false hk (by omega) hxu_2] at hchk_next
              rw [evalPoly_eq_evalSegSide hv false hblock hx_in_blk.1 hx_in_blk.2]
              rw [evalPoly_eq_evalSegSide hv false hk hxu_in_k.1 hxu_in_k.2]
              unfold evalSegSide at hchk_cur hchk_next ⊢
              simp only [Bool.false_eq_true, ↓reduceIte] at hchk_cur hchk_next ⊢
              have ha_next : segs[blockId]!.g0 + (nextT - segs[blockId]!.leftX) * segs[blockId]!.slopeG =
                  (segs[blockId]!.g0 + (curT - segs[blockId]!.leftX) * segs[blockId]!.slopeG) +
                    dist * segs[blockId]!.slopeG := by
                have : nextT - segs[blockId]!.leftX = (curT - segs[blockId]!.leftX) + dist := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have hb_next : segs[k]!.g0 + (nextT - shift - segs[k]!.leftX) * segs[k]!.slopeG =
                  (segs[k]!.g0 + (curT - shift - segs[k]!.leftX) * segs[k]!.slopeG) +
                    dist * segs[k]!.slopeG := by
                have : nextT - shift - segs[k]!.leftX = (curT - shift - segs[k]!.leftX) + dist := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have ha_x : segs[blockId]!.g0 + (x - segs[blockId]!.leftX) * segs[blockId]!.slopeG =
                  (segs[blockId]!.g0 + (curT - segs[blockId]!.leftX) * segs[blockId]!.slopeG) +
                    u * segs[blockId]!.slopeG := by
                have : x - segs[blockId]!.leftX = (curT - segs[blockId]!.leftX) + u := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have hb_x : segs[k]!.g0 + (x - shift - segs[k]!.leftX) * segs[k]!.slopeG =
                  (segs[k]!.g0 + (curT - shift - segs[k]!.leftX) * segs[k]!.slopeG) +
                    u * segs[k]!.slopeG := by
                have : x - shift - segs[k]!.leftX = (curT - shift - segs[k]!.leftX) + u := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              rw [ha_next, hb_next] at hchk_next
              rw [ha_x, hb_x]
              exact affine_endpoints_upper hd_pos hu_le hchk_cur hchk_next
            · simp only [↓reduceIte, decide_eq_true_eq] at hchk_cur hchk_next ⊢
              rw [evalPoly_eq_evalSegSide hv true hblock hx_blk1 (by omega)] at hchk_cur
              rw [evalPoly_eq_evalSegSide hv true hk hxu_1 hk_le_right] at hchk_cur
              rw [evalPoly_eq_evalSegSide hv true hblock (by omega) hx_blk2] at hchk_next
              rw [evalPoly_eq_evalSegSide hv true hk (by omega) hxu_2] at hchk_next
              rw [evalPoly_eq_evalSegSide hv true hblock hx_in_blk.1 hx_in_blk.2]
              rw [evalPoly_eq_evalSegSide hv true hk hxu_in_k.1 hxu_in_k.2]
              unfold evalSegSide at hchk_cur hchk_next ⊢
              simp only [↓reduceIte] at hchk_cur hchk_next ⊢
              have ha_next : segs[blockId]!.f0 + (nextT - segs[blockId]!.leftX) * segs[blockId]!.slopeF =
                  (segs[blockId]!.f0 + (curT - segs[blockId]!.leftX) * segs[blockId]!.slopeF) +
                    dist * segs[blockId]!.slopeF := by
                have : nextT - segs[blockId]!.leftX = (curT - segs[blockId]!.leftX) + dist := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have hb_next : segs[k]!.f0 + (nextT - shift - segs[k]!.leftX) * segs[k]!.slopeF =
                  (segs[k]!.f0 + (curT - shift - segs[k]!.leftX) * segs[k]!.slopeF) +
                    dist * segs[k]!.slopeF := by
                have : nextT - shift - segs[k]!.leftX = (curT - shift - segs[k]!.leftX) + dist := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have ha_x : segs[blockId]!.f0 + (x - segs[blockId]!.leftX) * segs[blockId]!.slopeF =
                  (segs[blockId]!.f0 + (curT - segs[blockId]!.leftX) * segs[blockId]!.slopeF) +
                    u * segs[blockId]!.slopeF := by
                have : x - segs[blockId]!.leftX = (curT - segs[blockId]!.leftX) + u := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              have hb_x : segs[k]!.f0 + (x - shift - segs[k]!.leftX) * segs[k]!.slopeF =
                  (segs[k]!.f0 + (curT - shift - segs[k]!.leftX) * segs[k]!.slopeF) +
                    u * segs[k]!.slopeF := by
                have : x - shift - segs[k]!.leftX = (curT - shift - segs[k]!.leftX) + u := by omega
                rw [this, Nat.add_mul, Nat.add_assoc]
              rw [ha_next, hb_next] at hchk_next
              rw [ha_x, hb_x]
              exact affine_endpoints_lower hd_pos hu_le hchk_cur hchk_next
        by_cases heq : nextT = right
        · rw [heq] at hseg_interval
          exact hseg_interval t ht1 ht2
        · dsimp only [nextT] at heq
          rw [if_neg (by simp [beq_iff_eq]; exact heq)] at hw
          have hnr : nextT < right := by dsimp only [nextT] at ⊢; omega
          have hnext_eq : nextT = segs[k]!.rightX + shift := by dsimp only [nextT] at hnr ⊢; omega
          have hk_next : k + 1 < segs.size := by
            cases Nat.lt_or_ge (k + 1) segs.size with
            | inl h => exact h
            | inr hge =>
              have hk_last : k = segs.size - 1 := by omega
              have : nextT - shift = segs[segs.size - 1]!.rightX := by rw [← hk_last, hnext_eq]; omega
              omega
          have hlink := (hv.2.2.2.2.2.2.2 k hk_next).1
          have hsub_eq : nextT - shift = segs[k + 1]!.leftX := by rw [hnext_eq, ← hlink]; omega
          have hk1_lt := valid_left_lt_right hv hk_next
          by_cases htle : t ≤ nextT
          · exact hseg_interval t ht1 htle
          · exact ih (k + 1) nextT (by omega) hk_next (by omega) (by omega) (by omega) (by omega)
              (fun _ => by omega) (fun _ => by omega) hw t (by omega) ht2

theorem checkShiftWalk_sound {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) (blockId shift right : Nat)
    (hblock : blockId < segs.size)
    (hright_le : right ≤ segs[blockId]!.rightX)
    (hright_tgt : right ≤ segs[segs.size - 1]!.rightX)
    (hshift_pos : shift ≥ 1)
    (k curT : Nat)
    (hk : k < segs.size)
    (hcur_s : S + shift ≤ curT)
    (hcur_r : curT ≤ right)
    (hcur_blk : segs[blockId]!.leftX ≤ curT)
    (hkL : segs[k]!.leftX ≤ curT - shift)
    (hklt : curT < right → curT - shift < segs[k]!.rightX)
    (hkeq : curT = right → curT - shift ≤ segs[k]!.rightX)
    (hw : checkShiftWalk side segs blockId shift right k curT = .ok ()) :
    ∀ t, curT ≤ t → t ≤ right → checkShiftAt side segs shift t = true :=
  checkShiftWalk_sound_aux hv side blockId shift right hblock hright_le hright_tgt hshift_pos
    (segs.size - k) k curT (Nat.le_refl _) hk hcur_s hcur_r hcur_blk hkL hklt hkeq hw

theorem checkShiftSegment_walk_sound {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    (side : Bool) (first lastLe : Array Nat) (j shift right : Nat)
    (hj : j < segs.size) (hright_le : right ≤ segs[j]!.rightX)
    (hright_end : right ≤ segs[segs.size - 1]!.rightX)
    (hshift_pos : shift ≥ 1)
    (hwalk_start : max (segs[j]!.leftX + 1) (S + shift) ≤ right)
    (hseg_chk : checkShiftSegment side S first lastLe segs j (segs[j]!.leftX + 1) right shift = .ok ()) :
    ∀ t, max (segs[j]!.leftX + 1) (S + shift) ≤ t → t ≤ right → checkShiftAt side segs shift t = true := by
  let left := segs[j]!.leftX + 1
  let begin := max left (S + shift)
  have hwalk_from_tail :
      (if begin ≤ right then
        let u0 := begin - shift
        match findSeg segs u0 with
        | none => Except.error ({ stage := Stage.block, blockId := j, constraint := "shift_find_seg", witness := u0 } : CheckError)
        | some k0 =>
          let kStart := if begin < right && u0 == segs[k0]!.rightX then k0 + 1 else k0
          checkShiftWalk side segs j shift right kStart begin
       else .ok ()) = .ok () →
      ∀ t, begin ≤ t → t ≤ right → checkShiftAt side segs shift t = true := by
    intro htail t ht1 ht2
    rw [if_pos hwalk_start] at htail
    dsimp only at htail
    cases hfnd : findSeg segs (begin - shift) with
    | none => rw [hfnd] at htail; cases htail
    | some k0 =>
      rw [hfnd] at htail
      dsimp only at htail
      obtain ⟨hk0_sz, hk0_a, hk0_b⟩ := findSeg_spec hfnd
      by_cases hadv : (begin < right && (begin - shift == segs[k0]!.rightX)) = true
      · rw [if_pos hadv] at htail
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hadv
        have hk0s : k0 + 1 < segs.size := by
          cases Nat.lt_or_ge (k0 + 1) segs.size with
          | inl h => exact h
          | inr hge =>
            have : k0 = segs.size - 1 := by omega
            rw [this] at hadv
            omega
        have hlink := (hv.2.2.2.2.2.2.2 k0 hk0s).1
        have hk1_lt := valid_left_lt_right hv hk0s
        exact checkShiftWalk_sound hv side j shift right hj hright_le hright_end hshift_pos
          (k0 + 1) begin hk0s (Nat.le_max_right _ _) hwalk_start
          (by have := Nat.le_max_left left (S + shift); omega)
          (by rw [hadv.2, hlink]; exact Nat.le_refl _) (fun _ => by omega) (fun _ => by omega) htail t ht1 ht2
      · rw [if_neg hadv] at htail
        have hnot : ¬(begin < right ∧ begin - shift = segs[k0]!.rightX) := by
          simpa [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hadv
        exact checkShiftWalk_sound hv side j shift right hj hright_le hright_end hshift_pos
          k0 begin hk0_sz (Nat.le_max_right _ _) hwalk_start
          (by have := Nat.le_max_left left (S + shift); omega)
          hk0_a (fun hlt => by omega) (fun _ => hk0_b) htail t ht1 ht2
  unfold checkShiftSegment at hseg_chk
  dsimp only [Bind.bind, Except.bind, left, begin] at hseg_chk ⊢
  by_cases hlj : segs[j]!.leftX + 1 < S + shift
  · rw [if_pos hlj] at hseg_chk
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte] at hseg_chk
      by_cases hbad : !(floorDiv (evalPoly false segs (min right (S + shift - 1))) ≤
          min (bisectLeft lastLe (segs[j]!.leftX + 1 - shift)) (floorDiv segs[0]!.g0) + 1)
      · rw [if_pos hbad] at hseg_chk; cases hseg_chk
      · rw [if_neg hbad] at hseg_chk; exact hwalk_from_tail hseg_chk
    · simp only [↓reduceIte] at hseg_chk
      by_cases hbad : !(first.size ≤ ceilDiv (evalPoly true segs (segs[j]!.leftX + 1)))
      · rw [if_pos hbad] at hseg_chk; cases hseg_chk
      · rw [if_neg hbad] at hseg_chk; exact hwalk_from_tail hseg_chk
  · rw [if_neg hlj] at hseg_chk
    exact hwalk_from_tail hseg_chk

theorem floorDiv_mul_le (y : Nat) : floorDiv y * SCALE ≤ y := by
  unfold floorDiv
  exact Nat.div_mul_le_self y SCALE

theorem lt_succ_floorDiv_mul (y : Nat) : y < (floorDiv y + 1) * SCALE := by
  unfold floorDiv
  have h1 : y % SCALE < SCALE := Nat.mod_lt y scale_pos
  have h2 := Nat.div_add_mod y SCALE
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

theorem le_ceilDiv_mul (y : Nat) : y ≤ ceilDiv y * SCALE := by
  unfold ceilDiv
  have hs := scale_pos
  have h1 := lt_succ_floorDiv_mul (y + SCALE - 1)
  unfold floorDiv at h1
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

theorem ceilDiv_mul_lt_add (y : Nat) : ceilDiv y * SCALE < y + SCALE := by
  unfold ceilDiv
  have hs := scale_pos
  have h1 : ((y + SCALE - 1) / SCALE) * SCALE ≤ y + SCALE - 1 :=
    Nat.div_mul_le_self (y + SCALE - 1) SCALE
  omega

theorem floorDiv_mono {y1 y2 : Nat} (h : y1 ≤ y2) : floorDiv y1 ≤ floorDiv y2 :=
  Nat.div_le_div_right h

theorem ceilDiv_mono {y1 y2 : Nat} (h : y1 ≤ y2) : ceilDiv y1 ≤ ceilDiv y2 :=
  Nat.div_le_div_right (by omega)

theorem floorDiv_add_scale_step {gx gp : Nat} (h : gx ≤ gp + SCALE) :
    floorDiv gx ≤ floorDiv gp + 1 := by
  have h1 : floorDiv gx * SCALE ≤ gx := floorDiv_mul_le gx
  have h2 : gp < (floorDiv gp + 1) * SCALE := lt_succ_floorDiv_mul gp
  have hlt : floorDiv gx * SCALE < (floorDiv gp + 2) * SCALE := by
    rw [Nat.add_mul] at h2 ⊢
    omega
  have hs := scale_pos
  cases Nat.lt_or_ge (floorDiv gp + 1) (floorDiv gx) with
  | inr hok => exact hok
  | inl hbad =>
    have hmul : (floorDiv gp + 2) * SCALE ≤ floorDiv gx * SCALE :=
      Nat.mul_le_mul_right SCALE hbad
    omega

theorem ceilDiv_add_scale_step {fp fx : Nat} (h : fp + SCALE ≤ fx) :
    ceilDiv fp + 1 ≤ ceilDiv fx := by
  have h1 : ceilDiv fp * SCALE < fp + SCALE := ceilDiv_mul_lt_add fp
  have h2 : fx ≤ ceilDiv fx * SCALE := le_ceilDiv_mul fx
  have hlt : ceilDiv fp * SCALE < ceilDiv fx * SCALE := by omega
  cases Nat.lt_or_ge (ceilDiv fp) (ceilDiv fx) with
  | inl hok => exact hok
  | inr hbad =>
    have hmul : ceilDiv fx * SCALE ≤ ceilDiv fp * SCALE :=
      Nat.mul_le_mul_right SCALE hbad
    omega

/-! ### 9. Top-Level Checker and Soundness Theorem -/

def checkWithSummary (seedFn : Nat → Nat) (S : Nat) (first lastLe : Array Nat)
    (knots : Array Knot) (target : Nat) : Except CheckError CheckReport := do
  checkSeedInit seedFn
  checkSeedRange seedFn 0 S
  checkVisits seedFn S first lastLe
  if !(S < target) then
    throw { stage := .polygon, blockId := 0, constraint := "target_not_above_seed", witness := target }
  let segs ← buildSegments S target (first.size - 1) (seedFn S) knots
  if !(checkSegs S target (first.size - 1) (seedFn S) segs) then
    throw { stage := .polygon, blockId := 0, constraint := "segment_invariant", witness := 0 }
  checkAllBlocks S target first lastLe segs 0 segs.size
  return {
    seedEnd := S
    target := target
    numBlocks := segs.size
    maxSeedHeight := first.size - 1
  }

def checkCertificate (cert : Certificate) : Except CheckError CheckReport := do
  if cert.seed.size == 0 then
    throw { stage := .seed, blockId := 0, constraint := "empty_seed", witness := 0 }
  let S := cert.seed.size - 1
  let seedFn := fun i => cert.seed.getD i 0
  let (first, lastLe) := buildVisits seedFn S
  checkWithSummary seedFn S first lastLe cert.knots cert.target

def checkByteSeedCertificate (cert : ByteSeedCertificate) : Except CheckError CheckReport := do
  let seedArr ← decodeSeedLE cert.seedBytes
  checkCertificate { seed := seedArr, knots := cert.knots, target := cert.target }

private theorem checkWithSummary_extract {seedFn : Nat → Nat} {S : Nat}
    {first lastLe : Array Nat} {knots : Array Knot} {target : Nat} {rep : CheckReport}
    (h : checkWithSummary seedFn S first lastLe knots target = .ok rep) :
    Prefix seedFn S ∧
    S < target ∧
    first.size > 0 ∧
    lastLe.size = first.size ∧
    first[0]! = 0 ∧
    (∀ {i j : Nat}, i ≤ j → j < first.size → first[i]! ≤ first[j]!) ∧
    (∀ {i j : Nat}, i ≤ j → j < lastLe.size → lastLe[i]! ≤ lastLe[j]!) ∧
    (∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!) ∧
    ∃ segs, buildSegments S target (first.size - 1) (seedFn S) knots = .ok segs ∧
      ValidSegs S target (first.size - 1) (seedFn S) segs ∧
      ∀ j < segs.size, checkSingleBlock S target first lastLe segs j = .ok () := by
  unfold checkWithSummary at h
  dsimp only [Bind.bind, Except.bind] at h
  cases h0 : checkSeedInit seedFn with
  | error e => rw [h0] at h; cases h
  | ok _ =>
    rw [h0] at h
    cases hr : checkSeedRange seedFn 0 S with
    | error e => rw [hr] at h; cases h
    | ok _ =>
      rw [hr] at h
      cases hv : checkVisits seedFn S first lastLe with
      | error e => rw [hv] at h; cases h
      | ok _ =>
        rw [hv] at h
        by_cases hStgt : S < target
        · simp only [hStgt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hbs : buildSegments S target (first.size - 1) (seedFn S) knots with
          | error e => rw [hbs] at h; cases h
          | ok segs =>
            rw [hbs] at h
            by_cases hcs' : checkSegs S target (first.size - 1) (seedFn S) segs = true
            · simp only [hcs', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hbl : checkAllBlocks S target first lastLe segs 0 segs.size with
              | error e => rw [hbl] at h; cases h
              | ok _ =>
                have hPre : Prefix seedFn S :=
                  prefix_of_init_and_steps h0 (fun n _ hn => checkSeedRange_sound 0 S hr n (Nat.zero_le _) (by omega))
                unfold checkVisits at hv
                dsimp only [Bind.bind, Except.bind] at hv
                by_cases hsz_bad : (first.size == 0 || lastLe.size != first.size) = true
                · simp [hsz_bad] at hv
                · simp only [hsz_bad, Bool.false_eq_true, ↓reduceIte] at hv
                  have hfsz : first.size > 0 := by
                    by_cases h1 : first.size = 0
                    · simp [h1] at hsz_bad
                    · omega
                  have hlsz : lastLe.size = first.size := by
                    by_cases h2 : lastLe.size = first.size
                    · exact h2
                    · have : (lastLe.size != first.size) = true := by simp [bne_iff_ne, h2]
                      simp [this] at hsz_bad
                  by_cases hf0_bad : (first[0]! != 0) = true
                  · simp [hf0_bad] at hv
                  · simp only [hf0_bad, Bool.false_eq_true, ↓reduceIte] at hv
                    have hf0' : first[0]! = 0 := by
                      cases hfx : first[0]! with
                      | zero => rfl
                      | succ k => simp [hfx] at hf0_bad
                    cases hm1 : checkMonotoneArray first 0 first.size "first_monotone" with
                    | error e => rw [hm1] at hv; cases hv
                    | ok _ =>
                      rw [hm1] at hv
                      cases hm2 : checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone" with
                      | error e => rw [hm2] at hv; cases hv
                      | ok _ =>
                        rw [hm2] at hv
                        have hmonoF : ∀ {i j : Nat}, i ≤ j → j < first.size → first[i]! ≤ first[j]! :=
                          monotone_of_adj (fun k hk =>
                            checkMonotoneArray_sound first "first_monotone" 0 first.size hm1 k (Nat.zero_le _) (by omega) hk)
                        have hmonoL : ∀ {i j : Nat}, i ≤ j → j < lastLe.size → lastLe[i]! ≤ lastLe[j]! :=
                          monotone_of_adj (fun k hk =>
                            checkMonotoneArray_sound lastLe "lastLe_monotone" 0 lastLe.size hm2 k (Nat.zero_le _) (by omega) hk)
                        have hve := checkVisitsEntries_sound seedFn first lastLe 0 (S + 1) hv
                        refine ⟨hPre, hStgt, hfsz, hlsz, hf0', hmonoF, hmonoL, ?_, segs, rfl, checkSegs_sound hcs', ?_⟩
                        · intro i hi
                          exact hve i (Nat.zero_le i) (by omega)
                        · intro j hj
                          exact checkAllBlocks_sound S target first lastLe segs 0 segs.size hbl j (Nat.zero_le j) (by omega)
            · simp only [hcs', Bool.not_false, ↓reduceIte] at h
              cases h
        · simp only [hStgt, decide_false, Bool.not_false, ↓reduceIte] at h
          cases h

private theorem evalPoly_S_eq {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs) (side : Bool) :
    evalPoly side segs S = if side then segs[0]!.f0 else segs[0]!.g0 := by
  have hseg_S : segs[0]!.leftX = S := hv.2.1
  rw [evalPoly_eq_evalSegSide hv side hv.1 (by rw [hseg_S]; exact Nat.le_refl _)
    (by rw [← hseg_S]; exact Nat.le_of_lt (valid_left_lt_right hv hv.1))]
  unfold evalSegSide
  cases side <;> simp [hseg_S]

private theorem step_pick_seg {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs)
    {x : Nat} (hx_gt : S < x) (hx_le : x ≤ target) :
    ∃ j, j < segs.size ∧ segs[j]!.leftX < x ∧ x ≤ segs[j]!.rightX := by
  have hsz := hv.1
  have hx_end : x ≤ segs[segs.size - 1]!.rightX := Nat.le_trans hx_le hv.2.2.2.2.2.1
  have hseg_S : segs[0]!.leftX = S := hv.2.1
  suffices hsuf : ∀ k, k < segs.size → x ≤ segs[k]!.rightX →
      ∃ j, j ≤ k ∧ segs[j]!.leftX < x ∧ x ≤ segs[j]!.rightX by
    obtain ⟨j, hj1, hj2, hj3⟩ := hsuf (segs.size - 1) (by omega) hx_end
    exact ⟨j, by omega, hj2, hj3⟩
  intro k
  induction k with
  | zero =>
    intro _ hxk
    exact ⟨0, Nat.le_refl 0, by rw [hseg_S]; exact hx_gt, hxk⟩
  | succ k ihk =>
    intro hk hxk
    by_cases hle : x ≤ segs[k]!.rightX
    · obtain ⟨j, hj1, hj2, hj3⟩ := ihk (by omega) hle
      exact ⟨j, by omega, hj2, hj3⟩
    · have hlink := (hv.2.2.2.2.2.2.2 k hk).1
      exact ⟨k + 1, Nat.le_refl _, by omega, hxk⟩

private theorem right_le_seg_end {S target maxSeedHeight seedEndVal : Nat} {segs : Array Segment}
    (hv : ValidSegs S target maxSeedHeight seedEndVal segs) {j : Nat} (hj : j < segs.size) :
    min segs[j]!.rightX target ≤ segs[segs.size - 1]!.rightX := by
  by_cases hj_last : j = segs.size - 1
  · subst hj_last; exact Nat.min_le_left _ _
  · have hch := (valid_chain_le hv (by omega : j ≤ segs.size - 1) (by omega)).2 (by omega)
    have hlt := valid_left_lt_right hv (by omega : segs.size - 1 < segs.size)
    exact Nat.le_trans (Nat.min_le_left _ _) (by omega)

private theorem checkSingleBlock_extract {S target : Nat} {first lastLe : Array Nat}
    {segs : Array Segment} {j : Nat}
    (hb : checkSingleBlock S target first lastLe segs j = .ok ()) :
    floorDiv segs[j]!.g0 ≤ ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ∧
    ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX ∧
    1 ≤ 1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ∧
    1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤
      1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ∧
    1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤
      segs[j]!.leftX + 1 ∧
    checkShiftSegment false S first lastLe segs j (segs[j]!.leftX + 1) (min segs[j]!.rightX target)
      (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) = .ok () ∧
    checkShiftSegment true S first lastLe segs j (segs[j]!.leftX + 1) (min segs[j]!.rightX target)
      (1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2) = .ok () := by
  unfold checkSingleBlock at hb
  by_cases h1 : (!(decide (floorDiv segs[j]!.g0 ≤ ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) &&
      decide (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX))) = true
  · rw [ite_eq_left h1] at hb
    cases hb
  · rw [ite_eq_right h1] at hb
    have hlbl' : floorDiv segs[j]!.g0 ≤ ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ∧
        ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX := by
      have h1' : (decide (floorDiv segs[j]!.g0 ≤ ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) &&
          decide (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX)) = true := by
        cases hbb : (decide (floorDiv segs[j]!.g0 ≤ ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) &&
            decide (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX))
        · exfalso; apply h1; rw [hbb]; rfl
        · rfl
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1'
      exact h1'
    by_cases h2 : (!(decide (1 ≤ 1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2) &&
        decide (1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤
          1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) &&
        decide (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤
          segs[j]!.leftX + 1))) = true
    · rw [ite_eq_left h2] at hb
      cases hb
    · rw [ite_eq_right h2] at hb
      have hdom' : 1 ≤ 1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ∧
          1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤
            1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ∧
          1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤
            segs[j]!.leftX + 1 := by
        have h2' : (decide (1 ≤ 1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2) &&
            decide (1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤
              1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) &&
            decide (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤
              segs[j]!.leftX + 1)) = true := by
          cases hbb : (decide (1 ≤ 1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2) &&
              decide (1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤
                1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) &&
              decide (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤
                segs[j]!.leftX + 1))
          · exfalso; apply h2; rw [hbb]; rfl
          · rfl
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
        exact ⟨h2'.1.1, h2'.1.2, h2'.2⟩
      cases hG : checkShiftSegment false S first lastLe segs j (segs[j]!.leftX + 1) (min segs[j]!.rightX target)
          (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) with
      | error _ => rw [hG] at hb; cases hb
      | ok u =>
        cases u
        rw [hG] at hb
        exact ⟨hlbl'.1, hlbl'.2, hdom'.1, hdom'.2.1, hdom'.2.2, rfl, hb⟩

private theorem step_jump_bounds {seedFn a : Nat → Nat} {S target : Nat}
    {first lastLe : Array Nat} {segs : Array Segment} {j n : Nat}
    (hv : ValidSegs S target (first.size - 1) (seedFn S) segs)
    (hmonoF : ∀ {u v : Nat}, u ≤ v → v < first.size → first[u]! ≤ first[v]!)
    (hmonoL : ∀ {u v : Nat}, u ≤ v → v < lastLe.size → lastLe[u]! ≤ lastLe[v]!)
    (hvisits : ∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!)
    (hf0_ceil : first.size - 1 ≤ ceilDiv segs[0]!.f0)
    (hj : j < segs.size) (hn_ge_S : S ≤ n) (hx_le_tgt : n + 1 ≤ target)
    (hj_lt : segs[j]!.leftX < n + 1) (hj_le : n + 1 ≤ segs[j]!.rightX)
    (ha_seed : ∀ i ≤ S, a i = seedFn i)
    (ha_env : ∀ i, S ≤ i → i ≤ n → floorDiv (evalPoly false segs i) ≤ a i ∧ a i ≤ ceilDiv (evalPoly true segs i))
    (hlbl_hi : ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1)) ≤ segs[j]!.leftX)
    (hdom_end : 1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 ≤ segs[j]!.leftX + 1) :
    let labelLo := floorDiv segs[j]!.g0
    let labelHi := ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))
    let shortest := 1 + lowValue S lastLe segs labelLo ^ 2
    let longest := 1 + highValue S first segs labelHi ^ 2
    a (a n) ^ 2 ≤ n ∧ n + 1 - longest ≤ n - a (a n) ^ 2 ∧ n - a (a n) ^ 2 ≤ n + 1 - shortest := by
  intro labelLo labelHi shortest longest
  have hseg_S : segs[0]!.leftX = S := hv.2.1
  have hs_ge_S : S ≤ segs[j]!.leftX := by rw [← hseg_S]; exact (valid_chain_le hv (Nat.zero_le j) hj).1
  have hright_le_end : min segs[j]!.rightX target ≤ segs[segs.size - 1]!.rightX := right_le_seg_end hv hj
  have han_lo : labelLo ≤ a n := by
    have h1 : evalPoly false segs segs[j]!.leftX = segs[j]!.g0 := by
      rw [evalPoly_eq_evalSegSide hv false hj (Nat.le_refl _) (Nat.le_of_lt (valid_left_lt_right hv hj))]
      unfold evalSegSide; simp
    have h2 : evalPoly false segs segs[j]!.leftX ≤ evalPoly false segs n :=
      evalPoly_mono hv false hs_ge_S (by omega) (by omega)
    have h3 := (ha_env n hn_ge_S (Nat.le_refl _)).1
    exact Nat.le_trans (floorDiv_mono (by rw [← h1]; exact h2)) h3
  have han_hi : a n ≤ labelHi := by
    have h1 : evalPoly true segs n ≤ evalPoly true segs (min segs[j]!.rightX target - 1) :=
      evalPoly_mono hv true hn_ge_S (by omega) (by omega)
    have h2 := (ha_env n hn_ge_S (Nat.le_refl _)).2
    exact Nat.le_trans h2 (ceilDiv_mono h1)
  have han_le_s : a n ≤ segs[j]!.leftX := Nat.le_trans han_hi hlbl_hi
  have han_le_n : a n ≤ n := Nat.le_trans han_le_s (by omega)
  have hlow_bound : lowValue S lastLe segs labelLo ≤ a (a n) := by
    unfold lowValue
    by_cases hlo_S : labelLo ≤ S
    · rw [ite_eq_left hlo_S]
      have hmin1 := Nat.min_le_left (bisectLeft lastLe labelLo) (floorDiv segs[0]!.g0)
      have hmin2 := Nat.min_le_right (bisectLeft lastLe labelLo) (floorDiv segs[0]!.g0)
      by_cases han_S : a n ≤ S
      · rw [ha_seed (a n) han_S]
        obtain ⟨_, _, v_le2⟩ := hvisits (a n) han_S
        obtain ⟨_, hspec_lt, _⟩ := bisectLeft_spec labelLo hmonoL
        have hnot_lt : ¬(seedFn (a n) < bisectLeft lastLe labelLo) := fun hlt => by
          have := hspec_lt (seedFn (a n)) hlt; omega
        exact Nat.le_trans hmin1 (by omega)
      · have han_gt : S ≤ a n := by omega
        have hgs := evalPoly_S_eq hv false
        simp only [Bool.false_eq_true, ↓reduceIte] at hgs
        have hmono_g := evalPoly_mono hv false (Nat.le_refl S) han_gt (by omega)
        have ha_g := (ha_env (a n) han_gt (by omega)).1
        rw [hgs] at hmono_g
        exact Nat.le_trans hmin2 (Nat.le_trans (floorDiv_mono hmono_g) ha_g)
    · rw [ite_eq_right hlo_S]
      have han_gt : S ≤ a n := by omega
      have hmono_g := evalPoly_mono hv false (by omega) han_lo (by omega)
      have ha_g := (ha_env (a n) han_gt (by omega)).1
      exact Nat.le_trans (floorDiv_mono hmono_g) ha_g
  have hhigh_bound : a (a n) ≤ highValue S first segs labelHi := by
    unfold highValue
    by_cases hlbl_S : labelHi ≤ S
    · rw [ite_eq_left hlbl_S]
      have han_S : a n ≤ S := Nat.le_trans han_hi hlbl_S
      rw [ha_seed (a n) han_S]
      obtain ⟨v_lt, v_ge1, _⟩ := hvisits (a n) han_S
      obtain ⟨_, _, hspec_gt⟩ := bisectRight_spec labelHi hmonoF
      have hlt_k : seedFn (a n) < bisectRight first labelHi := by
        cases Nat.lt_or_ge (seedFn (a n)) (bisectRight first labelHi) with
        | inl h => exact h
        | inr hge => have := hspec_gt (seedFn (a n)) hge v_lt; omega
      omega
    · rw [ite_eq_right hlbl_S]
      have hS_lt_lbl : S < labelHi := by dsimp only [labelHi]; omega
      by_cases han_S : a n ≤ S
      · rw [ha_seed (a n) han_S]
        obtain ⟨v_lt, _, _⟩ := hvisits (a n) han_S
        have hfs := evalPoly_S_eq hv true
        simp only [↓reduceIte] at hfs
        have hmono_f := evalPoly_mono hv true (Nat.le_refl S) (Nat.le_of_lt hS_lt_lbl) (by omega)
        rw [hfs] at hmono_f
        have h1 : seedFn (a n) ≤ first.size - 1 := by omega
        exact Nat.le_trans h1 (Nat.le_trans hf0_ceil (ceilDiv_mono hmono_f))
      · have han_gt : S ≤ a n := by omega
        have hmono_f := evalPoly_mono hv true han_gt han_hi (by omega)
        have ha_f := (ha_env (a n) han_gt (by omega)).2
        exact Nat.le_trans ha_f (ceilDiv_mono hmono_f)
  have hsq_lo : lowValue S lastLe segs labelLo ^ 2 ≤ a (a n) ^ 2 := Nat.pow_le_pow_left hlow_bound 2
  have hsq_hi : a (a n) ^ 2 ≤ highValue S first segs labelHi ^ 2 := Nat.pow_le_pow_left hhigh_bound 2
  have hsq_lo' : lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2 ≤ a (a n) ^ 2 := hsq_lo
  have hsq_hi' : a (a n) ^ 2 ≤
      highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2 := hsq_hi
  have hguard : a (a n) ^ 2 ≤ n := by omega
  refine ⟨hguard, ?_, ?_⟩
  · change n + 1 - (1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2) ≤
      n - a (a n) ^ 2
    omega
  · change n - a (a n) ^ 2 ≤ n + 1 - (1 + lowValue S lastLe segs (floorDiv segs[j]!.g0) ^ 2)
    omega

private theorem step_lower_update {seedFn a : Nat → Nat} {S target : Nat}
    {first lastLe : Array Nat} {segs : Array Segment} {j x p longest : Nat}
    (hv : ValidSegs S target (first.size - 1) (seedFn S) segs)
    (hmonoL : ∀ {u v : Nat}, u ≤ v → v < lastLe.size → lastLe[u]! ≤ lastLe[v]!)
    (hvisits : ∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!)
    (hj : j < segs.size) (hj_lt : segs[j]!.leftX < x) (hx_le_r : x ≤ min segs[j]!.rightX target)
    (hl_pos : 1 ≤ longest) (hp_lo : x - longest ≤ p) (hp_le_n : p ≤ x - 1)
    (hG : checkShiftSegment false S first lastLe segs j (segs[j]!.leftX + 1) (min segs[j]!.rightX target) longest = .ok ())
    (ha_seed : ∀ i ≤ S, a i = seedFn i)
    (ha_env : ∀ i, S ≤ i → i ≤ x - 1 → floorDiv (evalPoly false segs i) ≤ a i ∧ a i ≤ ceilDiv (evalPoly true segs i)) :
    floorDiv (evalPoly false segs x) ≤ a p + 1 := by
  have hseg_S : segs[0]!.leftX = S := hv.2.1
  have hright_le_end : min segs[j]!.rightX target ≤ segs[segs.size - 1]!.rightX := right_le_seg_end hv hj
  have hs_ge_S : S ≤ segs[j]!.leftX := by rw [← hseg_S]; exact (valid_chain_le hv (Nat.zero_le j) hj).1
  by_cases hxj : x < S + longest
  · have hlj : segs[j]!.leftX + 1 < S + longest := by omega
    unfold checkShiftSegment at hG
    dsimp only [Bind.bind, Except.bind] at hG
    rw [if_pos hlj] at hG
    simp only [Bool.false_eq_true, ↓reduceIte] at hG
    by_cases hbadG : !(floorDiv (evalPoly false segs (min (min segs[j]!.rightX target) (S + longest - 1))) ≤
        min (bisectLeft lastLe (segs[j]!.leftX + 1 - longest)) (floorDiv segs[0]!.g0) + 1)
    · rw [if_pos hbadG] at hG; cases hG
    · have hjunc' : floorDiv (evalPoly false segs (min (min segs[j]!.rightX target) (S + longest - 1))) ≤
          min (bisectLeft lastLe (segs[j]!.leftX + 1 - longest)) (floorDiv segs[0]!.g0) + 1 := by
        cases hdec : decide (floorDiv (evalPoly false segs (min (min segs[j]!.rightX target) (S + longest - 1))) ≤
            min (bisectLeft lastLe (segs[j]!.leftX + 1 - longest)) (floorDiv segs[0]!.g0) + 1)
        · exfalso; apply hbadG; rw [hdec]; rfl
        · exact of_decide_eq_true hdec
      have hx_min : x ≤ min (min segs[j]!.rightX target) (S + longest - 1) := by omega
      have hmono_x := evalPoly_mono hv false (by omega : S ≤ x) hx_min (by exact Nat.le_trans (Nat.min_le_left _ _) hright_le_end)
      have hfl_x := floorDiv_mono hmono_x
      have hbound_p : min (bisectLeft lastLe (segs[j]!.leftX + 1 - longest)) (floorDiv segs[0]!.g0) ≤ a p := by
        by_cases hp_S : p ≤ S
        · rw [ha_seed p hp_S]
          obtain ⟨_, _, hp_le2⟩ := hvisits p hp_S
          obtain ⟨_, hspec_lt, _⟩ := bisectLeft_spec (segs[j]!.leftX + 1 - longest) hmonoL
          have hle_bis : bisectLeft lastLe (segs[j]!.leftX + 1 - longest) ≤ seedFn p := by
            cases Nat.lt_or_ge (seedFn p) (bisectLeft lastLe (segs[j]!.leftX + 1 - longest)) with
            | inr h => exact h
            | inl hlt => have := hspec_lt (seedFn p) hlt; omega
          exact Nat.le_trans (Nat.min_le_left _ _) hle_bis
        · have hp_gt : S ≤ p := by omega
          have hgs := evalPoly_S_eq hv false
          simp only [Bool.false_eq_true, ↓reduceIte] at hgs
          have hmono_g := evalPoly_mono hv false (Nat.le_refl S) hp_gt (by omega)
          rw [hgs] at hmono_g
          have hap_g := (ha_env p hp_gt hp_le_n).1
          exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_trans (floorDiv_mono hmono_g) hap_g)
      omega
  · have hS_le_p0 : S ≤ x - longest := by omega
    have hS_le_p : S ≤ p := by omega
    have hwalk_ok := checkShiftSegment_walk_sound hv false first lastLe j longest (min segs[j]!.rightX target) hj
      (Nat.min_le_left _ _) hright_le_end hl_pos (by omega) hG
    have hshift_x := hwalk_ok x (by omega) hx_le_r
    unfold checkShiftAt at hshift_x
    have hgx : evalPoly false segs x ≤ evalPoly false segs (x - longest) + SCALE := by
      simpa using hshift_x
    have hstep_fl := floorDiv_add_scale_step hgx
    have hmono_g := evalPoly_mono hv false hS_le_p0 hp_lo (by omega)
    have hap_g := (ha_env p hS_le_p hp_le_n).1
    exact Nat.le_trans hstep_fl
      (Nat.add_le_add_right (Nat.le_trans (floorDiv_mono hmono_g) hap_g) 1)

private theorem step_upper_update {seedFn a : Nat → Nat} {S target : Nat}
    {first lastLe : Array Nat} {segs : Array Segment} {j x p shortest : Nat}
    (hv : ValidSegs S target (first.size - 1) (seedFn S) segs)
    (hvisits : ∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!)
    (hf0_ceil : first.size - 1 ≤ ceilDiv segs[0]!.f0)
    (hj : j < segs.size) (hj_lt : segs[j]!.leftX < x) (hx_le_r : x ≤ min segs[j]!.rightX target)
    (hs_pos : 1 ≤ shortest) (hp_hi : p ≤ x - shortest) (hp_le_n : p ≤ x - 1)
    (hF : checkShiftSegment true S first lastLe segs j (segs[j]!.leftX + 1) (min segs[j]!.rightX target) shortest = .ok ())
    (ha_seed : ∀ i ≤ S, a i = seedFn i)
    (ha_env : ∀ i, S ≤ i → i ≤ x - 1 → floorDiv (evalPoly false segs i) ≤ a i ∧ a i ≤ ceilDiv (evalPoly true segs i)) :
    a p + 1 ≤ ceilDiv (evalPoly true segs x) := by
  have hseg_S : segs[0]!.leftX = S := hv.2.1
  have hright_le_end : min segs[j]!.rightX target ≤ segs[segs.size - 1]!.rightX := right_le_seg_end hv hj
  have hs_ge_S : S ≤ segs[j]!.leftX := by rw [← hseg_S]; exact (valid_chain_le hv (Nat.zero_le j) hj).1
  by_cases hxp : x < S + shortest
  · have hlj : segs[j]!.leftX + 1 < S + shortest := by omega
    unfold checkShiftSegment at hF
    dsimp only [Bind.bind, Except.bind] at hF
    rw [if_pos hlj] at hF
    simp only [↓reduceIte] at hF
    by_cases hbadF : !(first.size ≤ ceilDiv (evalPoly true segs (segs[j]!.leftX + 1)))
    · rw [if_pos hbadF] at hF; cases hF
    · have hjunc' : first.size ≤ ceilDiv (evalPoly true segs (segs[j]!.leftX + 1)) := by
        cases hdec : decide (first.size ≤ ceilDiv (evalPoly true segs (segs[j]!.leftX + 1)))
        · exfalso; apply hbadF; rw [hdec]; rfl
        · exact of_decide_eq_true hdec
      have hp_S : p ≤ S := by omega
      rw [ha_seed p hp_S]
      have hvp := (hvisits p hp_S).1
      have hmono_f := evalPoly_mono hv true (by omega : S ≤ segs[j]!.leftX + 1) hj_lt (by omega)
      have hcf := ceilDiv_mono hmono_f
      omega
  · have hS_le_p1 : S ≤ x - shortest := by omega
    have hwalk_ok := checkShiftSegment_walk_sound hv true first lastLe j shortest (min segs[j]!.rightX target) hj
      (Nat.min_le_left _ _) hright_le_end hs_pos (by omega) hF
    have hshift_x := hwalk_ok x (by omega) hx_le_r
    unfold checkShiftAt at hshift_x
    have hfx : evalPoly true segs (x - shortest) + SCALE ≤ evalPoly true segs x := by
      simpa using hshift_x
    have hstep_cl := ceilDiv_add_scale_step hfx
    have hap_le_p1 : a p ≤ ceilDiv (evalPoly true segs (x - shortest)) := by
      by_cases hp_S : p ≤ S
      · rw [ha_seed p hp_S]
        have hvp := (hvisits p hp_S).1
        have hfs := evalPoly_S_eq hv true
        simp only [↓reduceIte] at hfs
        have hmono_f := evalPoly_mono hv true (Nat.le_refl S) hS_le_p1 (by omega)
        rw [hfs] at hmono_f
        exact Nat.le_trans (by omega) (Nat.le_trans hf0_ceil (ceilDiv_mono hmono_f))
      · have hp_gt : S ≤ p := by omega
        have hap_f := (ha_env p hp_gt hp_le_n).2
        have hmono_f := evalPoly_mono hv true hp_gt hp_hi (by omega)
        exact Nat.le_trans hap_f (ceilDiv_mono hmono_f)
    omega

/-- Propositional certificates bypass the monolithic knot builder and segment
scan. Every segment check still concerns the same immutable segment array. -/
theorem sound_of_validated_segments {seedFn : Nat → Nat} {S target : Nat}
    {first lastLe : Array Nat} {segs : Array Segment}
    (hPre : Prefix seedFn S)
    (hStgt : S ≤ target)
    (hmonoF : ∀ {i j : Nat}, i ≤ j → j < first.size → first[i]! ≤ first[j]!)
    (hmonoL : ∀ {i j : Nat}, i ≤ j → j < lastLe.size → lastLe[i]! ≤ lastLe[j]!)
    (hvisits : ∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!)
    (hv : ValidSegs S target (first.size - 1) (seedFn S) segs)
    (hblocks : ∀ j < segs.size, checkSingleBlock S target first lastLe segs j = .ok ()) :
    ∃ a : Nat → Nat, Prefix a target ∧
      (∀ i ≤ S, a i = seedFn i) ∧
      (∀ t, S ≤ t → t ≤ target →
        floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t)) := by
  have hg0_div : floorDiv segs[0]!.g0 ≤ seedFn S := by
    have hg0 := hv.2.2.1
    unfold floorDiv
    have : segs[0]!.g0 / SCALE ≤ (seedFn S * SCALE) / SCALE := Nat.div_le_div_right hg0
    simpa [Nat.mul_div_cancel _ scale_pos] using this
  have hf0_ceil : first.size - 1 ≤ ceilDiv segs[0]!.f0 := by
    have hle : (first.size - 1) * SCALE ≤ ceilDiv segs[0]!.f0 * SCALE :=
      Nat.le_trans hv.2.2.2.1 (le_ceilDiv_mul segs[0]!.f0)
    cases Nat.lt_or_ge (ceilDiv segs[0]!.f0) (first.size - 1) with
    | inr hok => exact hok
    | inl hbad =>
      have : ceilDiv segs[0]!.f0 * SCALE < (first.size - 1) * SCALE :=
        Nat.mul_lt_mul_of_pos_right hbad scale_pos
      omega
  have hind : ∀ m, m ≤ target - S →
      ∃ a : Nat → Nat, Prefix a (S + m) ∧
        (∀ i ≤ S, a i = seedFn i) ∧
        (∀ i, S ≤ i → i ≤ S + m →
          floorDiv (evalPoly false segs i) ≤ a i ∧ a i ≤ ceilDiv (evalPoly true segs i)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨seedFn, by simpa using hPre, fun _ _ => rfl, ?_⟩
      intro i hi1 hi2
      have his : i = S := by omega
      rw [his]
      have hevG := evalPoly_S_eq hv false
      have hevF := evalPoly_S_eq hv true
      simp only [Bool.false_eq_true, ↓reduceIte] at hevG
      simp only [↓reduceIte] at hevF
      rw [hevG, hevF]
      have hvisS := (hvisits S (Nat.le_refl S)).1
      exact ⟨hg0_div, Nat.le_trans (by omega) hf0_ceil⟩
    | succ m ih =>
      intro hm_le
      obtain ⟨a, ha_pre, ha_seed, ha_env⟩ := ih (by omega)
      let x := S + m + 1
      let n := S + m
      obtain ⟨j, hj, hj_lt, hj_le⟩ := step_pick_seg hv (by omega : S < x) (by omega : x ≤ target)
      obtain ⟨_, hlbl_hi, hsh_pos, hsh_le_lo, hdom_end, hG, hF⟩ := checkSingleBlock_extract (hblocks j hj)
      obtain ⟨hguard, hp_lo, hp_hi⟩ := step_jump_bounds hv hmonoF hmonoL hvisits hf0_ceil
        hj (by omega : S ≤ n) (by omega : n + 1 ≤ target) hj_lt hj_le ha_seed ha_env hlbl_hi hdom_end
      obtain ⟨hagree, hb_pre⟩ := Prefix.extendWith ha_pre hguard
      let p := n - a (a n) ^ 2
      let b : Nat → Nat := fun i => if i = n + 1 then a p + 1 else a i
      refine ⟨b, hb_pre, ?_, ?_⟩
      · intro i hi
        have hbi : b i = a i := by simpa [b, p, n] using hagree i (by omega)
        rw [hbi]
        exact ha_seed i hi
      · intro i hi1 hi2
        by_cases hieq : i = x
        · subst hieq
          have hbx : b x = a p + 1 := ite_eq_left rfl
          rw [hbx]
          have hlow_x := step_lower_update hv hmonoL hvisits hj hj_lt (Nat.le_min.mpr ⟨hj_le, by omega⟩)
            (by omega : 1 ≤ 1 + highValue S first segs (ceilDiv (evalPoly true segs (min segs[j]!.rightX target - 1))) ^ 2)
            hp_lo (Nat.sub_le n _) hG ha_seed ha_env
          have hhigh_x := step_upper_update hv hvisits hf0_ceil hj hj_lt (Nat.le_min.mpr ⟨hj_le, by omega⟩)
            hsh_pos hp_hi (Nat.sub_le n _) hF ha_seed ha_env
          exact ⟨hlow_x, hhigh_x⟩
        · have hbi : b i = a i := by simpa [b, p, n] using hagree i (by omega)
          rw [hbi]
          exact ha_env i hi1 (by omega)
  obtain ⟨a, ha_pre, ha_seed, ha_env⟩ := hind (target - S) (Nat.le_refl _)
  have hS_tgt : S + (target - S) = target := by omega
  rw [hS_tgt] at ha_pre ha_env
  exact ⟨a, ha_pre, ha_seed, ha_env⟩

/-- A piecemeal proof of segment validity implies the old Boolean predicate,
without any kernel evaluation of its scan. -/
theorem checkSegs_complete {S target maxSeedHeight seedEndVal : Nat}
    {segs : Array Segment}
    (h : ValidSegs S target maxSeedHeight seedEndVal segs) :
    checkSegs S target maxSeedHeight seedEndVal segs = true := by
  rcases h with ⟨hsz, h1, h2, h3, h4, h5, h6, h7⟩
  unfold checkSegs
  rw [dif_pos hsz]
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨u1,u2,u3,u4,u5⟩ := h6 j hj
    exact ⟨⟨⟨⟨u1,u2⟩,u3⟩,u4⟩,u5⟩
  · intro j hj
    obtain ⟨u1,u2,u3⟩ := h7 j (by omega)
    exact ⟨⟨u1,u2⟩,u3⟩

theorem checkWithSummary_sound_bound {seedFn : Nat → Nat} {S : Nat}
    {first lastLe : Array Nat} {knots : Array Knot} {target : Nat} {rep : CheckReport}
    (h : checkWithSummary seedFn S first lastLe knots target = .ok rep) :
    ∃ a : Nat → Nat, Prefix a target ∧
      (∀ i ≤ S, a i = seedFn i) ∧
      ∃ segs, buildSegments S target (first.size - 1) (seedFn S) knots = .ok segs ∧
        ValidSegs S target (first.size - 1) (seedFn S) segs ∧
        (∀ t, S ≤ t → t ≤ target → floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t)) := by
  obtain ⟨hPre, hStgt, hfsz, hlsz, hf0, hmonoF, hmonoL, hvisits, segs, hbuilt, hv, hblocks⟩ :=
    checkWithSummary_extract h
  obtain ⟨a, ha_pre, ha_seed, ha_env⟩ :=
    sound_of_validated_segments hPre (Nat.le_of_lt hStgt) hmonoF hmonoL hvisits hv hblocks
  exact ⟨a, ha_pre, ha_seed, segs, hbuilt, hv, ha_env⟩

#print axioms sound_of_validated_segments
#print axioms checkSegs_complete



/-- Backwards-compatible projection of the soundness theorem. -/
theorem checkWithSummary_sound {seedFn : Nat → Nat} {S : Nat}
    {first lastLe : Array Nat} {knots : Array Knot} {target : Nat} {rep : CheckReport}
    (h : checkWithSummary seedFn S first lastLe knots target = .ok rep) :
    ∃ a : Nat → Nat, Prefix a target ∧
      (∀ i ≤ S, a i = seedFn i) ∧
      ∃ segs, ValidSegs S target (first.size - 1) (seedFn S) segs ∧
        (∀ t, S ≤ t → t ≤ target → floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t)) := by
  obtain ⟨a, ha, hag, segs, _, hseg, henv⟩ := checkWithSummary_sound_bound h
  exact ⟨a, ha, hag, segs, hseg, henv⟩

#print axioms checkWithSummary_sound_bound

theorem checkCertificate_sound {cert : Certificate} {rep : CheckReport}
    (h : checkCertificate cert = .ok rep) :
    ∃ a : Nat → Nat, Prefix a cert.target ∧
      (∀ i < cert.seed.size, a i = cert.seed[i]!) := by
  unfold checkCertificate at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  · cases h
  · rename_i hne
    have hsz : cert.seed.size > 0 := by
      have : cert.seed.size ≠ 0 := by simpa using hne
      omega
    obtain ⟨a, ha_pre, ha_seed, _⟩ := checkWithSummary_sound h
    refine ⟨a, ha_pre, ?_⟩
    intro i hi
    rw [ha_seed i (by omega)]
    simp [Array.getD, hi]

theorem checkByteSeedCertificate_sound {cert : ByteSeedCertificate} {rep : CheckReport}
    (h : checkByteSeedCertificate cert = .ok rep) :
    ∃ a : Nat → Nat, Prefix a cert.target := by
  unfold checkByteSeedCertificate at h
  dsimp only [Bind.bind, Except.bind] at h
  cases hd : decodeSeedLE cert.seedBytes with
  | error e => rw [hd] at h; cases h
  | ok arr =>
    rw [hd] at h
    obtain ⟨a, ha_pre, _⟩ := checkCertificate_sound h
    exact ⟨a, ha_pre⟩

end FiniteChecker

end Mr002FormalF1
