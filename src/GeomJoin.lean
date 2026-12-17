import FiniteChecker
import ShardReplay

namespace Mr002TrillionShards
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

/-- Pointwise converse of `FiniteChecker.checkAllBlocks_sound`. -/
theorem checkAllBlocks_complete (S target : Nat) (first lastLe : Array Nat) (segs : Array Segment) :
    ∀ (lo span : Nat),
      (∀ j, lo ≤ j → j < lo + span → checkSingleBlock S target first lastLe segs j = .ok ()) →
      checkAllBlocks S target first lastLe segs lo span = .ok ()
  | lo, span, h => by
    unfold checkAllBlocks
    split
    · rfl
    · split
      · exact h lo (Nat.le_refl lo) (by omega)
      · have hleft := checkAllBlocks_complete S target first lastLe segs lo (span / 2)
          (fun j hj1 hj2 => h j hj1 (by omega))
        have hright := checkAllBlocks_complete S target first lastLe segs (lo + span / 2) (span - span / 2)
          (fun j hj1 hj2 => h j (by omega) (by omega))
        dsimp only
        rw [hleft]
        exact hright
termination_by _ span => span

/-- Append two adjacent verified block ranges `[lo, lo + n1)` and `[lo + n1, lo + n1 + n2)`. -/
theorem checkAllBlocks_append {S target : Nat} {first lastLe : Array Nat} {segs : Array Segment}
    {lo n1 n2 : Nat}
    (h1 : checkAllBlocks S target first lastLe segs lo n1 = .ok ())
    (h2 : checkAllBlocks S target first lastLe segs (lo + n1) n2 = .ok ()) :
    checkAllBlocks S target first lastLe segs lo (n1 + n2) = .ok () := by
  apply checkAllBlocks_complete
  intro j hj1 hj2
  by_cases hlt : j < lo + n1
  · exact checkAllBlocks_sound S target first lastLe segs lo n1 h1 j hj1 hlt
  · exact checkAllBlocks_sound S target first lastLe segs (lo + n1) n2 h2 j (by omega) (by omega)

/-- Symmetric interval join `[lo, mid)` ++ `[mid, hi)` via `checkAllBlocks_sound` + `checkAllBlocks_complete`. -/
theorem joinBlocks {S target : Nat} {first lastLe : Array Nat} {segs : Array Segment}
    {lo mid hi : Nat} (hlm : lo ≤ mid) (hmh : mid ≤ hi)
    (hl : checkAllBlocks S target first lastLe segs lo (mid - lo) = .ok ())
    (hr : checkAllBlocks S target first lastLe segs mid (hi - mid) = .ok ()) :
    checkAllBlocks S target first lastLe segs lo (hi - lo) = .ok () := by
  have hmid : lo + (mid - lo) = mid := by omega
  have hspan : (mid - lo) + (hi - mid) = hi - lo := by omega
  rw [← hspan]
  apply checkAllBlocks_append hl
  rw [hmid]
  exact hr

/-- Connect modular `buildSegments` + `checkSegs` + `checkAllBlocks` to `ShardReplay.finish`. -/
theorem finish_of_parts {S seedEnd : Nat} {first lastLe : Array Nat}
    {knots : Array Knot} {segs : Array Segment} {target : Nat}
    (hStgt : S < target)
    (hbuild : buildSegments S target (first.size - 1) seedEnd knots = .ok segs)
    (hsegs : checkSegs S target (first.size - 1) seedEnd segs = true)
    (hblocks : checkAllBlocks S target first lastLe segs 0 segs.size = .ok ()) :
    finish S seedEnd first lastLe knots target =
      .ok { seedEnd := S, target := target, numBlocks := segs.size, maxSeedHeight := first.size - 1 } := by
  unfold finish
  have h1 : (!(decide (S < target))) = false := by simp [hStgt]
  have h2 : (!(checkSegs S target (first.size - 1) seedEnd segs)) = false := by simp [hsegs]
  simp only [Bind.bind, Except.bind, h1, Bool.false_eq_true, ↓reduceIte, hbuild, h2, hblocks]
  rfl

#print axioms checkAllBlocks_complete
#print axioms checkAllBlocks_append
#print axioms joinBlocks
#print axioms finish_of_parts

end Mr002TrillionShards
