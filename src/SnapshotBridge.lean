import FiniteChecker
import TailContinuation

namespace Mr002FormalF1.TailContinuation
open Core FiniteChecker
set_option autoImplicit false

/-- Read an entire old row from the same certified polygon. The seed can
    oscillate: only the rounded envelopes, not the recurrence, are monotone. -/
theorem snapshot_of_envelope {a : Nat → Nat} {S B H E X L U d : Nat} {segs : Array Segment}
    (hv : ValidSegs S B H E segs)
    (henv : ∀ t, S ≤ t → t ≤ B →
      floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t))
    (hseed : ∀ t, t ≤ S → a t ≤ U)
    (hSX : S ≤ X) (hXB : X ≤ B) (hSL : S ≤ L) (hLB : L ≤ B)
    (hu : ceilDiv (evalPoly true segs X) ≤ U)
    (hl : L ≤ floorDiv (evalPoly false segs X))
    (hd : d ≤ floorDiv (evalPoly false segs L)) : Snapshot a B X L U d := by
  have hright : B ≤ segs[segs.size - 1]!.rightX := hv.2.2.2.2.2.1
  have lowerAt (x y : Nat) (hs : S ≤ x) (hx : x ≤ B)
      (hy : y ≤ floorDiv (evalPoly false segs x)) :
      ∀ t, x ≤ t → t ≤ B → y ≤ a t := by
    intro t hxt htb
    have hmono := evalPoly_mono hv false hs hxt (Nat.le_trans htb hright)
    exact Nat.le_trans (Nat.le_trans hy (floorDiv_mono hmono))
      (henv t (Nat.le_trans hs hxt) htb).1
  refine ⟨?_, lowerAt X L hSX hXB hl, lowerAt L d hSL hLB hd⟩
  intro t htx
  by_cases hs : t ≤ S
  · exact hseed t hs
  · have hst : S ≤ t := Nat.le_of_not_ge hs
    have hmono := evalPoly_mono hv true hst htx (Nat.le_trans hXB hright)
    exact Nat.le_trans (henv t hst (Nat.le_trans htx hXB)).2
      (Nat.le_trans (ceilDiv_mono hmono) hu)

/-- A legal prefix already supplies the seed-height bound when S ≤ U. -/
theorem snapshot_of_prefix_envelope {a : Nat → Nat} {S B H E X L U d : Nat} {segs : Array Segment}
    (hv : ValidSegs S B H E segs)
    (henv : ∀ t, S ≤ t → t ≤ B →
      floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t))
    (ha : Prefix a B) (hSU : S ≤ U)
    (hSX : S ≤ X) (hXB : X ≤ B) (hSL : S ≤ L) (hLB : L ≤ B)
    (hu : ceilDiv (evalPoly true segs X) ≤ U)
    (hl : L ≤ floorDiv (evalPoly false segs X))
    (hd : d ≤ floorDiv (evalPoly false segs L)) : Snapshot a B X L U d := by
  refine snapshot_of_envelope hv henv ?_ hSX hXB hSL hLB hu hl hd
  intro t ht
  have htB := Nat.le_trans ht (Nat.le_trans hSX hXB)
  exact Nat.le_trans (ha.bound t htB) (Nat.le_trans ht hSU)

#print axioms snapshot_of_envelope
#print axioms snapshot_of_prefix_envelope

end Mr002FormalF1.TailContinuation
