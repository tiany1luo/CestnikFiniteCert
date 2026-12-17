import FiniteChecker

namespace Mr002FormalF1.ShardReplay
open Core FiniteChecker
set_option autoImplicit false

/-- Recover the exact checker result from separately proved pointwise visit bounds. -/
theorem entriesComplete (a : Nat → Nat) (first lastLe : Array Nat) :
    ∀ (lo span : Nat),
      (∀ i, lo ≤ i → i < lo + span →
        a i < first.size ∧ first[a i]! ≤ i ∧ i ≤ lastLe[a i]!) →
      checkVisitsEntries a first lastLe lo span = .ok ()
  | lo, span, h => by
    unfold checkVisitsEntries
    split
    · rfl
    · split
      · rename_i hOne
        obtain ⟨hv, hf, hl⟩ := h lo (Nat.le_refl lo) (by omega)
        have hf' : first[a lo] ≤ lo := by simpa [hv] using hf
        simp [hv, hf', hl]
      · have hleft := entriesComplete a first lastLe lo (span / 2)
          (fun i h1 h2 => h i h1 (by omega))
        have hright := entriesComplete a first lastLe (lo + span / 2) (span - span / 2)
          (fun i h1 h2 => h i (by omega) (by omega))
        dsimp only
        rw [hleft]
        exact hright
termination_by _ span => span

theorem joinVisits {a : Nat → Nat} {first lastLe : Array Nat} {lo mid hi : Nat}
    (hl : checkVisitsEntries a first lastLe lo (mid-lo) = .ok ())
    (hr : checkVisitsEntries a first lastLe mid (hi-mid) = .ok ()) :
    checkVisitsEntries a first lastLe lo (hi-lo) = .ok () := by
  apply entriesComplete
  intro i il iu
  by_cases h : i < mid
  · exact checkVisitsEntries_sound a first lastLe lo (mid-lo) hl i il (by omega)
  · exact checkVisitsEntries_sound a first lastLe mid (hi-mid) hr i (by omega) (by omega)

/-- The small metadata check excludes the full visit-entry scan. -/
def checkVisitHeader (first lastLe : Array Nat) : Except CheckError Unit := do
  if first.size == 0 || lastLe.size != first.size then
    throw { stage := .summary, blockId := 0, constraint := "summary_size", witness := first.size }
  if first[0]! != 0 then
    throw { stage := .summary, blockId := 0, constraint := "first_zero", witness := first[0]! }
  checkMonotoneArray first 0 first.size "first_monotone"
  checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone"

/-- In the final assembly use proved output facts, with no evaluation of the seed or visit scans. -/
theorem visitsFromParts {a : Nat → Nat} {S : Nat} {first lastLe : Array Nat}
    (hh : checkVisitHeader first lastLe = .ok ())
    (he : checkVisitsEntries a first lastLe 0 (S + 1) = .ok ()) :
    checkVisits a S first lastLe = .ok () := by
  unfold checkVisitHeader at hh
  unfold checkVisits
  dsimp only [Bind.bind, Except.bind] at hh ⊢
  split at hh
  · rename_i h
    simp at hh
  · rename_i h
    simp only [h] at hh ⊢
    split at hh
    · rename_i h2
      simp at hh
    · rename_i h2
      simp only [h2] at hh ⊢
      cases hm : checkMonotoneArray first 0 first.size "first_monotone" with
      | error e => simp [hm] at hh
      | ok u =>
        cases u
        have hn : checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone" = .ok () := by
          simpa [hm] using hh
        simpa [hm, hn] using he

/-- Only polygon and block arithmetic, after the seed and visits have been checked modularly. -/
def finish (S seedEnd : Nat) (first lastLe : Array Nat)
    (knots : Array Knot) (target : Nat) : Except CheckError CheckReport := do
  if !(S < target) then
    throw { stage := .polygon, blockId := 0, constraint := "target_not_above_seed", witness := target }
  let segs ← buildSegments S target (first.size - 1) seedEnd knots
  if !(checkSegs S target (first.size - 1) seedEnd segs) then
    throw { stage := .polygon, blockId := 0, constraint := "segment_invariant", witness := 0 }
  checkAllBlocks S target first lastLe segs 0 segs.size
  return {seedEnd := S, target := target, numBlocks := segs.size, maxSeedHeight := first.size - 1}

/-- A successful seed check, visit check and small geometric check suffice.
This theorem links the parts without running the whole checker in one kernel reduction. -/
theorem checkFromParts {a : Nat → Nat} {S target : Nat} {first lastLe : Array Nat}
    {knots : Array Knot}
    (hz : checkSeedInit a = .ok ())
    (hs : checkSeedRange a 0 S = .ok ())
    (hv : checkVisits a S first lastLe = .ok ()) :
    checkWithSummary a S first lastLe knots target = finish S (a S) first lastLe knots target := by
  simp only [checkWithSummary, finish, Bind.bind, Except.bind, hz, hs, hv]

#print axioms checkFromParts

/-- The exact four lookup positions determine a seed transition result.
The parent arithmetic here is only a lookup formula; checkSeedStep separately
tests validity of the inner index and the jump before evaluating that lookup. -/
theorem seedStepFootprint {a b : Nat → Nat} {n : Nat}
    (hcur : a n = b n)
    (hinner : a (b n) = b (b n))
    (hnext : a (n+1) = b (n+1))
    (hparent : a ((n+1) - (1 + b (b n) * b (b n))) =
      b ((n+1) - (1 + b (b n) * b (b n)))) :
    checkSeedStep a n = checkSeedStep b n := by
  simp only [checkSeedStep, hcur, hinner, hnext, hparent]

/-- Slice-based verification can use a compact representation, provided it agrees
with the master seed at every certified transition's actual query addresses. -/
theorem rangeCongr {a b : Nat → Nat} :
    ∀ lo span, (∀ i, lo ≤ i → i < lo+span → checkSeedStep a i = checkSeedStep b i) →
      checkSeedRange a lo span = checkSeedRange b lo span
  | lo, span, h => by
    rw [checkSeedRange, checkSeedRange]
    by_cases hz : span = 0
    · simp [hz]
    · by_cases hu : span = 1
      · simp [hu, h lo (Nat.le_refl _) (by omega)]
      · simp only [hz, hu, ↓reduceIte]
        have hl := rangeCongr (a := a) (b := b) lo (span/2)
          (fun i hi hj => h i hi (by omega))
        have hr := rangeCongr (a := a) (b := b) (lo+span/2) (span-span/2)
          (fun i hi hj => h i (by omega) (by omega))
        rw [hl, hr]
termination_by _ span => span

#print axioms seedStepFootprint
#print axioms rangeCongr

#print axioms entriesComplete
#print axioms joinVisits
#print axioms visitsFromParts
end Mr002FormalF1.ShardReplay
