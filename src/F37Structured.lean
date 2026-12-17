import P7IICertificate

namespace Mr002FormalF1.F37
open Core FiniteChecker TailContinuation
open MR002.Tail (B C D A1 A2 U1 U2 V)
set_option autoImplicit false

theorem extendEnvelope {S H E : Nat} {segs : Array Segment} {a : Nat → Nat}
    (hS : S ≤ L1Seed) (hv : ValidSegs S B H E segs) (ha : Prefix a B)
    (henv : ∀ t, S ≤ t → t ≤ B →
      floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t))
    (hpoints : P7IIAnchors segs) :
    ∀ n ≤ 366242872985157909402876744417033315273, ∃ v, OptionMirror.a n = some v := by
  obtain ⟨⟨u1,l1,d1⟩,⟨u2,l2,d2⟩,⟨uC,lC,dC⟩⟩ := hpoints
  have h1 := snapshot_of_prefix_envelope hv henv ha
    (Nat.le_trans hS (by decide : L1Seed ≤ U1))
    (Nat.le_trans hS (by decide : L1Seed ≤ A1)) (by decide : A1 ≤ B)
    hS (by decide : L1Seed ≤ B) u1 l1 d1
  have h2 := snapshot_of_prefix_envelope hv henv ha
    (Nat.le_trans hS (by decide : L1Seed ≤ U2))
    (Nat.le_trans hS (by decide : L1Seed ≤ A2)) (by decide : A2 ≤ B)
    (Nat.le_trans hS (by decide : L1Seed ≤ L2Seed)) (by decide : L2Seed ≤ B)
    u2 l2 d2
  have hC := snapshot_of_prefix_envelope hv henv ha
    (Nat.le_trans hS (by decide : L1Seed ≤ V))
    (Nat.le_trans hS (by decide : L1Seed ≤ C)) (by decide : C ≤ B)
    (Nat.le_trans hS (by decide : L1Seed ≤ OSeed)) (by decide : OSeed ≤ B)
    uC lC dC
  exact p7ii_option_defined ha h1 h2 hC

theorem certifiedEnvelope
    {S : Nat} {seedFn : Nat → Nat} {first lastLe : Array Nat} {segs : Array Segment}
    (hp : Prefix seedFn S) (hSB : S ≤ B)
    (hf : ∀ {i j : Nat}, i ≤ j → j < first.size → first[i]! ≤ first[j]!)
    (hl : ∀ {i j : Nat}, i ≤ j → j < lastLe.size → lastLe[i]! ≤ lastLe[j]!)
    (hvis : ∀ i ≤ S, seedFn i < first.size ∧ first[seedFn i]! ≤ i ∧ i ≤ lastLe[seedFn i]!)
    (hv : ValidSegs S B (first.size - 1) (seedFn S) segs)
    (hb : ∀ j < segs.size, checkSingleBlock S B first lastLe segs j = .ok ()) :
    ∃ a : Nat → Nat, Prefix a B ∧
      (∀ t, S ≤ t → t ≤ B →
        floorDiv (evalPoly false segs t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true segs t)) := by
  obtain ⟨a, ha, _, henv⟩ := sound_of_validated_segments hp hSB @hf @hl hvis hv hb
  exact ⟨a,ha,henv⟩

#print axioms extendEnvelope
#print axioms certifiedEnvelope
end Mr002FormalF1.F37
