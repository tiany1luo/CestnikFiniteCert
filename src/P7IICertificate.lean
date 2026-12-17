import SnapshotBridge
import P7IITail

/-! # MR002: structured certificate interface for P7-II's extension -/
namespace Mr002FormalF1.TailContinuation
open Core FiniteChecker
open MR002.Tail (B C D A1 A2 U1 U2 V)
set_option autoImplicit false

abbrev RowAnchors (segs : Array Segment) (X L U d : Nat) : Prop :=
  ceilDiv (evalPoly true segs X) ≤ U ∧
  L ≤ floorDiv (evalPoly false segs X) ∧
  d ≤ floorDiv (evalPoly false segs L)

abbrev P7IIAnchors (segs : Array Segment) : Prop :=
  RowAnchors segs A1 L1Seed U1 d1Seed ∧
  RowAnchors segs A2 L2Seed U2 d2Seed ∧
  RowAnchors segs C OSeed V dOSeed

/-- Nine numeric comparisons on the reconstructed polygon, not three
    unbounded claims about the actual recurrence. -/
def checkP7IIAnchors (segs : Array Segment) : Bool := decide (P7IIAnchors segs)

theorem checkP7IIAnchors_sound {segs : Array Segment}
    (h : checkP7IIAnchors segs = true) : P7IIAnchors segs :=
  of_decide_eq_true h

theorem p7ii_from_summary_certificate
    {seedFn : Nat → Nat} {S : Nat} {first lastLe : Array Nat} {knots : Array Knot}
    {rep : CheckReport} {segs : Array Segment}
    (hS : S ≤ L1Seed)
    (hcert : checkWithSummary seedFn S first lastLe knots B = .ok rep)
    (hbuild : buildSegments S B (first.size - 1) (seedFn S) knots = .ok segs)
    (hpoints : checkP7IIAnchors segs = true) :
    ∃ g : Nat → Nat, Prefix g 366242872985157909402876744417033315273 ∧
      (∀ i ≤ S, g i = seedFn i) ∧ NoReturn g B C (D+1) := by
  obtain ⟨a, ha, hag, poly, hpoly, hv, henv⟩ := checkWithSummary_sound_bound hcert
  have he : poly = segs := Except.ok.inj (hpoly.symm.trans hbuild)
  subst poly
  obtain ⟨⟨u1,l1,d1⟩,⟨u2,l2,d2⟩,⟨uC,lC,dC⟩⟩ := checkP7IIAnchors_sound hpoints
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
  obtain ⟨g,hg,hga,hnr⟩ := p7ii_extend_to_D_succ ha h1 h2 hC
  exact ⟨g,hg, fun i hi => (hga i (Nat.le_trans hi (Nat.le_trans hS (by decide : L1Seed ≤ B)))).trans (hag i hi), hnr⟩

theorem p7ii_from_summary_option
    {seedFn : Nat → Nat} {S : Nat} {first lastLe : Array Nat} {knots : Array Knot}
    {rep : CheckReport} {segs : Array Segment}
    (hS : S ≤ L1Seed)
    (hcert : checkWithSummary seedFn S first lastLe knots B = .ok rep)
    (hbuild : buildSegments S B (first.size - 1) (seedFn S) knots = .ok segs)
    (hpoints : checkP7IIAnchors segs = true) :
    ∀ n ≤ 366242872985157909402876744417033315273, ∃ v, OptionMirror.a n = some v := by
  obtain ⟨g,hg,_,_⟩ := p7ii_from_summary_certificate hS hcert hbuild hpoints
  intro n hn
  exact ⟨g n, OptionMirror.a_eq_some_of_Prefix hg hn⟩

#print axioms checkP7IIAnchors_sound
#print axioms p7ii_from_summary_certificate
#print axioms p7ii_from_summary_option
end Mr002FormalF1.TailContinuation
