import FiniteChecker
import ShardReplay

/-!
  MR002-F23-SEED-BATCH: Reusable shard-composition & data-binding core.
  Pure Lean 4.37.0-rc2 core (zero sorry/admit/custom axioms/native_decide).
  Status: prepared statically by Hydrogen; pending kernel compilation by Dot.
-/
namespace Mr002F23SeedBatch
open Mr002FormalF1.Core
open Mr002FormalF1.FiniteChecker
open Mr002FormalF1.ShardReplay
set_option autoImplicit false

def isOkUnit : Except CheckError Unit → Bool
  | .ok () => true
  | .error _ => false

theorem ok_of_isOkUnit {c : Except CheckError Unit} (h : isOkUnit c = true) : c = .ok () := by
  cases c with
  | error _ => cases h
  | ok u => cases u; rfl

/-- Parameterized sufficient-width packed `NTree` builder (`wordBits` bits per leaf entry).
    Handles arbitrary unsigned integer widths (e.g., 8, 16, 32, 64) so larger seeds never truncate. -/
def packedBits (w data : Nat) : Nat → NTree
  | 0 => .leaf (data % (1 <<< w))
  | h + 1 => .node (packedBits w data h) (packedBits w (data >>> (w * (1 <<< h))) h)

def zeroTree : Nat → NTree
  | 0 => .leaf 0
  | h + 1 => .node (zeroTree h) (zeroTree h)

/-! ### 1. Explicit-Footprint Master Binding (`rangeCongr` & `visitsCongr`) -/

theorem mem_all_eq {a b : Nat → Nat} :
    ∀ (xs : List Nat), xs.all (fun i => a i == b i) = true → ∀ i ∈ xs, a i = b i
  | [], _, _, hmem => nomatch hmem
  | x :: xs, hall, i, hmem => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
    cases List.mem_cons.mp hmem with
    | inl h => subst h; exact hall.1
    | inr h => exact mem_all_eq xs hall.2 i h

theorem visitsCongr {a b : Nat → Nat} (first lastLe : Array Nat) :
    ∀ (lo span : Nat), (∀ i, lo ≤ i → i < lo + span → a i = b i) →
      checkVisitsEntries a first lastLe lo span = checkVisitsEntries b first lastLe lo span
  | lo, span, h => by
    rw [checkVisitsEntries, checkVisitsEntries]
    by_cases hz : span = 0
    · simp [hz]
    · by_cases hu : span = 1
      · simp only [↓reduceIte, hu, hz, h lo (Nat.le_refl lo) (by omega)]
      · simp only [hz, ↓reduceIte, hu]
        have hl := visitsCongr first lastLe lo (span / 2) (fun i hi1 hi2 => h i hi1 (by omega))
        have hr := visitsCongr first lastLe (lo + span / 2) (span - span / 2)
          (fun i hi1 hi2 => h i (by omega) (by omega))
        rw [hl, hr]
termination_by _ span => span

/-- Lift a slice-verified step range onto `master` via explicit footprint agreement and `rangeCongr`. -/
theorem step_range_of_slice {master slice : Nat → Nat} {lo span : Nat} {fp : List Nat}
    (hfp : fp.all (fun i => master i == slice i) = true)
    (hcover : (List.range span).all (fun k =>
      let n := lo + k
      fp.contains n && fp.contains (slice n) && fp.contains (n + 1) &&
        fp.contains ((n + 1) - (1 + slice (slice n) * slice (slice n)))) = true)
    (hslice : checkSeedRange slice lo span = .ok ()) :
    checkSeedRange master lo span = .ok () := by
  have hag := mem_all_eq fp hfp
  rw [List.all_eq_true] at hcover
  have hcongr : checkSeedRange master lo span = checkSeedRange slice lo span := by
    apply rangeCongr
    intro n hn1 hn2
    have hk : n - lo ∈ List.range span := List.mem_range.mpr (by omega)
    have hcov := hcover (n - lo) hk
    have hnl : lo + (n - lo) = n := by omega
    rw [hnl] at hcov
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hcov
    rcases hcov with ⟨⟨⟨hm1, hm2⟩, hm3⟩, hm4⟩
    exact seedStepFootprint (hag _ hm1) (hag _ hm2) (hag _ hm3) (hag _ hm4)
  rw [hcongr, hslice]

/-- Lift a slice-verified visit range onto `master` via explicit footprint agreement and `visitsCongr`. -/
theorem visits_range_of_slice {master slice : Nat → Nat} {first lastLe : Array Nat}
    {lo span : Nat} {fp : List Nat}
    (hfp : fp.all (fun i => master i == slice i) = true)
    (hcover : (List.range span).all (fun k => fp.contains (lo + k)) = true)
    (hslice : checkVisitsEntries slice first lastLe lo span = .ok ()) :
    checkVisitsEntries master first lastLe lo span = .ok () := by
  have hag := mem_all_eq fp hfp
  rw [List.all_eq_true] at hcover
  have hcongr : checkVisitsEntries master first lastLe lo span = checkVisitsEntries slice first lastLe lo span := by
    apply visitsCongr
    intro i hi1 hi2
    have hk : i - lo ∈ List.range span := List.mem_range.mpr (by omega)
    have hcov := hcover (i - lo) hk
    have hil : lo + (i - lo) = i := by omega
    rw [hil] at hcov
    simp only [List.contains_eq_mem, decide_eq_true_eq] at hcov
    exact hag i hcov
  rw [hcongr, hslice]

/-! ### 2. Balanced Tree Interval Merger & Gap/Duplicate/Bounds Rejection -/

/-- Checked interval join: requires exact adjacency `a.1 + a.2 == b.1` (rejects gaps, overlaps, duplicates). -/
def mergeAdj? (a b : Nat × Nat) : Option (Nat × Nat) :=
  if a.1 + a.2 == b.1 then some (a.1, a.2 + b.2) else none

def mergeBalancedAux? : Nat → List (Nat × Nat) → Option (Nat × Nat)
  | _, [] => none
  | _, [x] => some x
  | 0, _ => none
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match mergeBalancedAux? fuel (xs.take mid), mergeBalancedAux? fuel (xs.drop mid) with
    | some l, some r => mergeAdj? l r
    | _, _ => none

/-- Balanced binary-tree reduction over half-open intervals `(lo, span)` with recursion depth `O(log n)`. -/
def mergeBalanced? (xs : List (Nat × Nat)) : Option (Nat × Nat) :=
  mergeBalancedAux? (xs.length + 1) xs

private theorem mem_take_self {α : Type} :
    ∀ (n : Nat) (xs : List α) {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | n + 1, a :: as, x, h => by
    simp only [List.take_succ_cons, List.mem_cons] at h
    cases h with
    | inl he => exact he ▸ List.mem_cons_self
    | inr ht => exact List.mem_cons_of_mem a (mem_take_self n as ht)

private theorem mem_drop_self {α : Type} :
    ∀ (n : Nat) (xs : List α) {x : α}, x ∈ xs.drop n → x ∈ xs
  | 0, _, _, h => by simpa using h
  | _ + 1, [], _, h => by simp at h
  | n + 1, a :: as, x, h => by
    simp only [List.drop_succ_cons] at h
    exact List.mem_cons_of_mem a (mem_drop_self n as h)

theorem mergeAdj?_reject_gap {a b : Nat × Nat} (hgap : a.1 + a.2 < b.1) :
    mergeAdj? a b = none := by
  unfold mergeAdj?
  have hne : (a.1 + a.2 == b.1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem mergeAdj?_reject_dup_or_overlap {a b : Nat × Nat} (hov : b.1 < a.1 + a.2) :
    mergeAdj? a b = none := by
  unfold mergeAdj?
  have hne : (a.1 + a.2 == b.1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

/-! ### 3. Balanced Step & Visit Composition (`steps_link` & `joinVisits`) -/

def StepShardsValid (a : Nat → Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ xs, ∀ n, p.1 ≤ n → n < p.1 + p.2 → Step a n

theorem mergeAdj?_step_sound {a : Nat → Nat} {x y z : Nat × Nat}
    (hx : ∀ n, x.1 ≤ n → n < x.1 + x.2 → Step a n)
    (hy : ∀ n, y.1 ≤ n → n < y.1 + y.2 → Step a n)
    (hm : mergeAdj? x y = some z) :
    ∀ n, z.1 ≤ n → n < z.1 + z.2 → Step a n := by
  unfold mergeAdj? at hm
  split at hm
  · rename_i heq
    have hbe : x.1 + x.2 = y.1 := by simpa [beq_iff_eq] using heq
    simp only [Option.some.injEq] at hm
    subst hm
    have hy' : ∀ n, x.1 + x.2 ≤ n → n < x.1 + (x.2 + y.2) → Step a n := by
      intro n h1 h2
      exact hy n (hbe ▸ h1) (by omega)
    exact steps_link hx hy'
  · cases hm

theorem mergeBalancedAux?_step_sound {a : Nat → Nat} :
    ∀ (fuel : Nat) (xs : List (Nat × Nat)) (res : Nat × Nat),
      StepShardsValid a xs →
      mergeBalancedAux? fuel xs = some res →
      ∀ n, res.1 ≤ n → n < res.1 + res.2 → Step a n
  | fuel, [], res, _, hm => by cases fuel <;> simp [mergeBalancedAux?] at hm
  | fuel, [x], res, hv, hm => by
    cases fuel with
    | zero =>
      simp only [mergeBalancedAux?, Option.some.injEq] at hm
      subst hm
      exact hv x List.mem_cons_self
    | succ _ =>
      simp only [mergeBalancedAux?, Option.some.injEq] at hm
      subst hm
      exact hv x List.mem_cons_self
  | 0, _ :: _ :: _, _, _, hm => by simp [mergeBalancedAux?] at hm
  | fuel + 1, x :: y :: xs, res, hv, hm => by
    let all := x :: y :: xs
    let mid := all.length / 2
    have hvl : StepShardsValid a (all.take mid) :=
      fun p hp => hv p (mem_take_self mid all hp)
    have hvr : StepShardsValid a (all.drop mid) :=
      fun p hp => hv p (mem_drop_self mid all hp)
    change (match mergeBalancedAux? fuel (all.take mid), mergeBalancedAux? fuel (all.drop mid) with
      | some l, some r => mergeAdj? l r
      | _, _ => none) = some res at hm
    cases hl : mergeBalancedAux? fuel (all.take mid) with
    | none => simp [hl] at hm
    | some l =>
      cases hr : mergeBalancedAux? fuel (all.drop mid) with
      | none => simp [hl, hr] at hm
      | some r =>
        have hm' : mergeAdj? l r = some res := by simpa [hl, hr] using hm
        exact mergeAdj?_step_sound (mergeBalancedAux?_step_sound fuel _ l hvl hl)
          (mergeBalancedAux?_step_sound fuel _ r hvr hr) hm'

theorem mergeStepBalanced?_sound {a : Nat → Nat} {xs : List (Nat × Nat)} {res : Nat × Nat}
    (hv : StepShardsValid a xs) (hm : mergeBalanced? xs = some res) :
    ∀ n, res.1 ≤ n → n < res.1 + res.2 → Step a n :=
  mergeBalancedAux?_step_sound (xs.length + 1) xs res hv hm

def VisitShardsValid (a : Nat → Nat) (first lastLe : Array Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ xs, checkVisitsEntries a first lastLe p.1 p.2 = .ok ()

theorem mergeAdj?_visit_sound {a : Nat → Nat} {first lastLe : Array Nat} {x y z : Nat × Nat}
    (hx : checkVisitsEntries a first lastLe x.1 x.2 = .ok ())
    (hy : checkVisitsEntries a first lastLe y.1 y.2 = .ok ())
    (hm : mergeAdj? x y = some z) :
    checkVisitsEntries a first lastLe z.1 z.2 = .ok () := by
  unfold mergeAdj? at hm
  split at hm
  · rename_i heq
    have hbe : x.1 + x.2 = y.1 := by simpa [beq_iff_eq] using heq
    simp only [Option.some.injEq] at hm
    subst hm
    have hy' : checkVisitsEntries a first lastLe (x.1 + x.2) ((x.1 + x.2 + y.2) - (x.1 + x.2)) = .ok () := by
      have hsub : (x.1 + x.2 + y.2) - (x.1 + x.2) = y.2 := by omega
      rw [hsub, hbe]
      exact hy
    have hx' : checkVisitsEntries a first lastLe x.1 ((x.1 + x.2) - x.1) = .ok () := by
      have hsub : (x.1 + x.2) - x.1 = x.2 := by omega
      rw [hsub]
      exact hx
    have hres := joinVisits (lo := x.1) (mid := x.1 + x.2) (hi := x.1 + x.2 + y.2) hx' hy'
    have hspan : (x.1 + x.2 + y.2) - x.1 = x.2 + y.2 := by omega
    rw [hspan] at hres
    exact hres
  · cases hm

theorem mergeBalancedAux?_visit_sound {a : Nat → Nat} {first lastLe : Array Nat} :
    ∀ (fuel : Nat) (xs : List (Nat × Nat)) (res : Nat × Nat),
      VisitShardsValid a first lastLe xs →
      mergeBalancedAux? fuel xs = some res →
      checkVisitsEntries a first lastLe res.1 res.2 = .ok ()
  | fuel, [], res, _, hm => by cases fuel <;> simp [mergeBalancedAux?] at hm
  | fuel, [x], res, hv, hm => by
    cases fuel with
    | zero =>
      simp only [mergeBalancedAux?, Option.some.injEq] at hm
      subst hm
      exact hv x List.mem_cons_self
    | succ _ =>
      simp only [mergeBalancedAux?, Option.some.injEq] at hm
      subst hm
      exact hv x List.mem_cons_self
  | 0, _ :: _ :: _, _, _, hm => by simp [mergeBalancedAux?] at hm
  | fuel + 1, x :: y :: xs, res, hv, hm => by
    let all := x :: y :: xs
    let mid := all.length / 2
    have hvl : VisitShardsValid a first lastLe (all.take mid) :=
      fun p hp => hv p (mem_take_self mid all hp)
    have hvr : VisitShardsValid a first lastLe (all.drop mid) :=
      fun p hp => hv p (mem_drop_self mid all hp)
    change (match mergeBalancedAux? fuel (all.take mid), mergeBalancedAux? fuel (all.drop mid) with
      | some l, some r => mergeAdj? l r
      | _, _ => none) = some res at hm
    cases hl : mergeBalancedAux? fuel (all.take mid) with
    | none => simp [hl] at hm
    | some l =>
      cases hr : mergeBalancedAux? fuel (all.drop mid) with
      | none => simp [hl, hr] at hm
      | some r =>
        have hm' : mergeAdj? l r = some res := by simpa [hl, hr] using hm
        exact mergeAdj?_visit_sound (mergeBalancedAux?_visit_sound fuel _ l hvl hl)
          (mergeBalancedAux?_visit_sound fuel _ r hvr hr) hm'

theorem mergeVisitBalanced?_sound {a : Nat → Nat} {first lastLe : Array Nat}
    {xs : List (Nat × Nat)} {res : Nat × Nat}
    (hv : VisitShardsValid a first lastLe xs) (hm : mergeBalanced? xs = some res) :
    checkVisitsEntries a first lastLe res.1 res.2 = .ok () :=
  mergeBalancedAux?_visit_sound (xs.length + 1) xs res hv hm

/-! ### 4. Distinct Source `[0, S)` vs Visit `[0, S + 1)` Domain Completeness & Closure -/

/-- Exact transition domain predicate: requires `[0, S)` (excludes step `S` which reads `S + 1`). -/
def stepsComplete? (S : Nat) (xs : List (Nat × Nat)) : Bool :=
  match mergeBalanced? xs with
  | some p => (p.1 == 0) && (p.2 == S)
  | none => false

/-- Exact visit domain predicate: requires `[0, S + 1)` (must include terminal entry `S`). -/
def visitsComplete? (S : Nat) (xs : List (Nat × Nat)) : Bool :=
  match mergeBalanced? xs with
  | some p => (p.1 == 0) && (p.2 == S + 1)
  | none => false

theorem stepsComplete?_sound {a : Nat → Nat} {S : Nat} {xs : List (Nat × Nat)}
    (hv : StepShardsValid a xs) (hc : stepsComplete? S xs = true) :
    ∀ n, 0 ≤ n → n < S → Step a n := by
  unfold stepsComplete? at hc
  cases hm : mergeBalanced? xs with
  | none => simp [hm] at hc
  | some p =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq] at hc
    have hp := mergeStepBalanced?_sound hv hm
    rcases hc with ⟨hp1, hp2⟩
    intro n hn1 hn2
    exact hp n (by omega) (by omega)

theorem visitsComplete?_sound {a : Nat → Nat} {first lastLe : Array Nat} {S : Nat}
    {xs : List (Nat × Nat)}
    (hv : VisitShardsValid a first lastLe xs) (hc : visitsComplete? S xs = true) :
    checkVisitsEntries a first lastLe 0 (S + 1) = .ok () := by
  unfold visitsComplete? at hc
  cases hm : mergeBalanced? xs with
  | none => simp [hm] at hc
  | some p =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq] at hc
    have hp := mergeVisitBalanced?_sound hv hm
    rcases hc with ⟨hp1, hp2⟩
    rw [hp1, hp2] at hp
    exact hp

/-- Self-contained `SeedReuse.checkSeedRange_of_prefix` so callers need only `FiniteChecker` + `ShardReplay`. -/
theorem checkSeedStep_of_prefix {a : Nat → Nat} {S n : Nat}
    (hp : Prefix a S) (hn : n < S) : checkSeedStep a n = .ok () := by
  obtain ⟨p, hsum, hval⟩ := hp.2 n hn
  rw [Nat.pow_two] at hsum
  have hcur := hp.bound n (Nat.le_of_lt hn)
  have hshift : 1 + a (a n) * a (a n) ≤ n + 1 := by omega
  have hparent : n + 1 - (1 + a (a n) * a (a n)) = p := by omega
  simp [checkSeedStep, hcur, hshift, hparent, hval]

theorem checkSeedRange_of_prefix {a : Nat → Nat} {S : Nat} (hp : Prefix a S) :
    ∀ lo span : Nat, lo + span ≤ S → checkSeedRange a lo span = .ok ()
  | lo, span, hend => by
    unfold checkSeedRange
    split
    · rfl
    · split
      · exact checkSeedStep_of_prefix hp (by omega)
      · dsimp only
        rw [checkSeedRange_of_prefix hp lo (span / 2) (by omega)]
        exact checkSeedRange_of_prefix hp (lo + span / 2) (span - span / 2) (by omega)
termination_by _ span => span

/-- Monotone array header bridge (from `Seed23VisitHeader.lean`) for arbitrary parameterized seeds. -/
theorem monoComplete (a : Array Nat) (tag : String) :
    ∀ lo span, (∀ i, lo ≤ i → i < lo + span → i + 1 < a.size → a[i]! ≤ a[i + 1]!) →
      checkMonotoneArray a lo span tag = .ok ()
  | lo, span, h => by
    unfold checkMonotoneArray
    split
    · rfl
    · split
      · by_cases hs : lo + 1 < a.size
        · have hv := h lo (Nat.le_refl lo) (by omega) hs
          have hv' : a[lo]! ≤ a[lo + 1]'hs := by
            simpa only [getElem!_pos a (lo + 1) hs] using hv
          simp [hs, hv']
        · simp [hs]
      · dsimp only
        rw [monoComplete a tag lo (span / 2) (fun i h1 h2 h3 => h i h1 (by omega) h3)]
        exact monoComplete a tag (lo + span / 2) (span - span / 2)
          (fun i h1 h2 h3 => h i (by omega) (by omega) h3)
termination_by _ span => span

def monotoneFrom : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: ys => decide (x ≤ y) && monotoneFrom y ys

def monotoneList : List Nat → Bool
  | [] => true
  | x :: xs => monotoneFrom x xs

theorem monotoneFrom_sound : ∀ xs x, monotoneFrom x xs = true → (x :: xs).Pairwise (· ≤ ·)
  | [], _, _ => by simp
  | y :: ys, x, h => by
    have h' : x ≤ y ∧ monotoneFrom y ys = true := by
      simpa [monotoneFrom, Bool.and_eq_true] using h
    have hy := monotoneFrom_sound ys y h'.2
    refine List.pairwise_cons.mpr ⟨?_, hy⟩
    intro z hz
    rcases List.mem_cons.mp hz with he | hm
    · subst z; exact h'.1
    · exact Nat.le_trans h'.1 (List.rel_of_pairwise_cons hy hm)

theorem monotoneList_sound : ∀ xs, monotoneList xs = true → xs.Pairwise (· ≤ ·)
  | [], _ => .nil
  | x :: xs, h => monotoneFrom_sound xs x h

theorem monoFromList (a : Array Nat) (tag : String)
    (h : monotoneList a.toList = true) :
    checkMonotoneArray a 0 a.size tag = .ok () := by
  apply monoComplete
  intro i _ _ hi
  have hi' : i < a.size := by omega
  have h₁ : i < a.toList.length := by simpa using hi'
  have h₂ : i + 1 < a.toList.length := by simpa using hi
  have hp := List.Pairwise.rel_getElem_of_lt h₁ h₂ (monotoneList_sound a.toList h) (Nat.lt_succ_self _)
  simpa [hi', hi] using hp

theorem headerFromParts (first lastLe : Array Nat)
    (hs : (first.size == 0 || lastLe.size != first.size) = false)
    (hz : (first[0]! != 0) = false)
    (hF : checkMonotoneArray first 0 first.size "first_monotone" = .ok ())
    (hL : checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone" = .ok ()) :
    checkVisitHeader first lastLe = .ok () := by
  simp only [checkVisitHeader, hs, hz, Bool.false_eq_true, ↓reduceIte, Bind.bind,
    Except.bind, hF, hL]

/-- End-to-end seed + visit batch closure interface ready for `ShardReplay.checkFromParts`
    (or patched `sound_of_validated_segments`). -/
theorem closeSeedAndVisits {a : Nat → Nat} {first lastLe : Array Nat} {S : Nat}
    {stepXs visitXs : List (Nat × Nat)}
    (h0 : checkSeedInit a = .ok ())
    (hsValid : StepShardsValid a stepXs)
    (hsDone : stepsComplete? S stepXs = true)
    (hvHdr : checkVisitHeader first lastLe = .ok ())
    (hvValid : VisitShardsValid a first lastLe visitXs)
    (hvDone : visitsComplete? S visitXs = true) :
    Prefix a S ∧ checkVisits a S first lastLe = .ok () ∧ checkSeedRange a 0 S = .ok () := by
  have hSteps : ∀ n, 0 ≤ n → n < S → Step a n := stepsComplete?_sound hsValid hsDone
  have hPre : Prefix a S := prefix_of_init_and_steps h0 hSteps
  have hEntries : checkVisitsEntries a first lastLe 0 (S + 1) = .ok () :=
    visitsComplete?_sound hvValid hvDone
  have hVis : checkVisits a S first lastLe = .ok () := visitsFromParts hvHdr hEntries
  have hRng : checkSeedRange a 0 S = .ok () := checkSeedRange_of_prefix hPre 0 S (by omega)
  exact ⟨hPre, hVis, hRng⟩

#print axioms step_range_of_slice
#print axioms visits_range_of_slice
#print axioms mergeStepBalanced?_sound
#print axioms mergeVisitBalanced?_sound
#print axioms stepsComplete?_sound
#print axioms visitsComplete?_sound
#print axioms checkSeedRange_of_prefix
#print axioms headerFromParts
#print axioms closeSeedAndVisits

end Mr002F23SeedBatch
