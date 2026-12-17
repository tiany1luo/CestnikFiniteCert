import FiniteChecker

namespace Mr002FormalF1.FiniteChecker
set_option autoImplicit false

def CellFacts (s : Segment) : Prop :=
  s.leftX < s.rightX ∧ s.slopeG > 0 ∧ s.slopeF > 0 ∧ s.g0 ≤ s.f0 ∧
    s.g0 + (s.rightX - s.leftX) * s.slopeG ≤
      s.f0 + (s.rightX - s.leftX) * s.slopeF

def SeamFacts (s t : Segment) : Prop :=
  s.rightX = t.leftX ∧
    s.g0 + (s.rightX - s.leftX) * s.slopeG = t.g0 ∧
    s.f0 + (s.rightX - s.leftX) * s.slopeF = t.f0

instance (s : Segment) : Decidable (CellFacts s) := by unfold CellFacts; infer_instance
instance (s t : Segment) : Decidable (SeamFacts s t) := by unfold SeamFacts; infer_instance

def shapeCheck (segs : Array Segment) (lo span : Nat) : Bool :=
  (List.range span).all fun off =>
    let j := lo + off
    decide (j < segs.size) && decide (CellFacts segs[j]!) &&
      (if j + 1 < segs.size then decide (SeamFacts segs[j]! segs[j + 1]!) else true)

def ShapesWithin (segs : Array Segment) (lo span : Nat) : Prop :=
  ∀ j, lo ≤ j → j < lo + span →
    j < segs.size ∧ CellFacts segs[j]! ∧
      (j + 1 < segs.size → SeamFacts segs[j]! segs[j + 1]!)

theorem shapeCheck_sound {segs : Array Segment} {lo span : Nat}
    (h : shapeCheck segs lo span = true) : ShapesWithin segs lo span := by
  intro j hlo hhi
  unfold shapeCheck at h
  have hh := List.all_eq_true.mp h (j - lo) (List.mem_range.mpr (by omega))
  dsimp only at hh
  have hj : lo + (j - lo) = j := by omega
  rw [hj] at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1.1, hh.1.2, fun hs => by
    have he := hh.2
    rw [if_pos hs, decide_eq_true_eq] at he
    exact he⟩

theorem shapes_append {segs : Array Segment} {lo a b : Nat}
    (ha : ShapesWithin segs lo a)
    (hb : ShapesWithin segs (lo + a) b) :
    ShapesWithin segs lo (a + b) := by
  intro j hj0 hj1
  by_cases he : j < lo + a
  · exact ha j hj0 he
  · exact hb j (by omega) (by omega)

theorem valid_of_shapes {segs : Array Segment} {S target maxSeedHeight seedEndVal : Nat}
    (hn : segs.size ≥ 1)
    (hstart : segs[0]!.leftX = S)
    (hg : segs[0]!.g0 ≤ seedEndVal * SCALE)
    (hf : maxSeedHeight * SCALE ≤ segs[0]!.f0)
    (hleft : segs[segs.size - 1]!.leftX < target)
    (hright : target ≤ segs[segs.size - 1]!.rightX)
    (hshapes : ShapesWithin segs 0 segs.size) :
    ValidSegs S target maxSeedHeight seedEndVal segs :=
  ⟨hn,hstart,hg,hf,hleft,hright,
    fun j hj => (hshapes j (Nat.zero_le _) (by simpa using hj)).2.1,
    fun j hj => (hshapes j (Nat.zero_le _) (by omega)).2.2 hj⟩

private def firstTest : Segment := ⟨0,1,0,0,1,1⟩
private def nextTest : Segment := ⟨1,2,1,1,1,1⟩
private def good : Array Segment := #[firstTest,nextTest]
private def seamBad : Array Segment := #[firstTest,{ nextTest with f0 := 2 }]
theorem two_shape_shards : ValidSegs 0 2 0 0 good := by
  apply valid_of_shapes <;> try decide
  exact shapes_append (a := 1) (b := 1)
      (shapeCheck_sound (by decide +kernel)) (shapeCheck_sound (by decide +kernel))
theorem broken_boundary_rejected : shapeCheck seamBad 0 1 = false := by decide +kernel

#print axioms shapeCheck_sound
#print axioms shapes_append
#print axioms valid_of_shapes
#print axioms two_shape_shards
#print axioms broken_boundary_rejected

end Mr002FormalF1.FiniteChecker
