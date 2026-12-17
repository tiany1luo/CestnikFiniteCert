import TailArithmetic
import TailContinuation

/-! # P7-II: conditional certification to D+1 from the old Phase 4V snapshots -/
namespace Mr002FormalF1.TailContinuation
open Core
open MR002.Tail
set_option autoImplicit false

abbrev L1Seed : Nat := 3871252630
abbrev L2Seed : Nat := 6081095308
abbrev OSeed : Nat := 6119213718
abbrev d1Seed : Nat := 53141
abbrev d2Seed : Nat := 66110
abbrev dOSeed : Nat := 66302

/-- The old prefix and exactly the three audited rows suffice to establish the
    next guard at every already generated endpoint, without assuming its successor. -/
theorem p7ii_tail_guard {seed f : Nat → Nat} {n : Nat}
    (h1 : Snapshot seed B A1 L1Seed U1 d1Seed)
    (h2 : Snapshot seed B A2 L2Seed U2 d2Seed)
    (hc : Snapshot seed B C OSeed V dOSeed)
    (hn : B ≤ n) (hd : n ≤ D) (hf : Prefix f n)
    (hag : ∀ i ≤ B, f i = seed i) (hnr : NoReturn f B C n) :
    C + (f (f n))^2 ≤ n := by
  have hCB : C ≤ B := by decide
  have hs1 := h1.transport (show A1 ≤ B by decide) hag
  have hs2 := h2.transport (show A2 ≤ B by decide) hag
  have hsC := hc.transport hCB hag
  have hcut (t : Nat) (htC : C ≤ t) (htn : t ≤ n) : OSeed ≤ f t :=
    cut_lower hf hnr hsC.lower t htC htn
  have hnn : f n ≤ n := hf.bound n (Nat.le_refl n)
  have houter' := row_scaled hf hsC hcut hCB (by decide : OSeed ≤ OSeed)
    (by decide : dOSeed ≤ OSeed) n (Nat.le_trans hCB hn) (Nat.le_refl n)
  have houter : O*f n+C ≤ O*(V+1)+n := by
    have hO : O = 1+dOSeed^2 := by decide
    simpa only [hO] using houter'
  have hb1 : Bound A1 U1 I1 (f n) (f (f n)) := by
    refine ⟨hs1.upper (f n), ?_⟩
    intro hi
    have hh := row_scaled hf hs1 hcut hCB (by decide : L1Seed ≤ OSeed)
      (by decide : d1Seed ≤ OSeed) (f n) (Nat.le_of_lt hi) hnn
    have hI : I1 = 1+d1Seed^2 := by decide
    simpa only [hI] using hh
  have hb2 : Bound A2 U2 I2 (f n) (f (f n)) := by
    refine ⟨hs2.upper (f n), ?_⟩
    intro hi
    have hh := row_scaled hf hs2 hcut hCB (by decide : L2Seed ≤ OSeed)
      (by decide : d2Seed ≤ OSeed) (f n) (Nat.le_of_lt hi) hnn
    have hI : I2 = 1+d2Seed^2 := by decide
    simpa only [hI] using hh
  exact safe hn hd houter hb1 hb2

/-- Conditional extension: no enumeration or formal revalidation of the old
    Phase 4V certificate is hidden in this statement. -/
theorem p7ii_extend_to_D_succ {seed : Nat → Nat} (hseed : Prefix seed B)
    (h1 : Snapshot seed B A1 L1Seed U1 d1Seed)
    (h2 : Snapshot seed B A2 L2Seed U2 d2Seed)
    (hc : Snapshot seed B C OSeed V dOSeed) :
    ∃ g : Nat → Nat, Prefix g 366242872985157909402876744417033315273 ∧
      (∀ i ≤ B, g i = seed i) ∧ NoReturn g B C (D+1) := by
  have hg := bounded_extend (D := D) (C := C) hseed (by decide : B ≤ D)
    (fun f n hn hd hf hag hnr => p7ii_tail_guard h1 h2 hc hn hd hf hag hnr)
  exact hg

/-- The finite endpoint theorem phrased in the public recurrence's Option mirror. -/
theorem p7ii_option_defined {seed : Nat → Nat} (hseed : Prefix seed B)
    (h1 : Snapshot seed B A1 L1Seed U1 d1Seed)
    (h2 : Snapshot seed B A2 L2Seed U2 d2Seed)
    (hc : Snapshot seed B C OSeed V dOSeed) :
    ∀ n ≤ 366242872985157909402876744417033315273, ∃ v, OptionMirror.a n = some v := by
  obtain ⟨g,hg,_,_⟩ := p7ii_extend_to_D_succ hseed h1 h2 hc
  intro n hn
  exact ⟨g n, OptionMirror.a_eq_some_of_Prefix hg hn⟩

#print axioms p7ii_tail_guard
#print axioms p7ii_extend_to_D_succ
#print axioms p7ii_option_defined
end Mr002FormalF1.TailContinuation
