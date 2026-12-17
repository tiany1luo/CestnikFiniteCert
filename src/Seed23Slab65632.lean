import Seed23
/-! Bounded positive checks on the same 16-bit master seed; no overlap with prior slabs. -/
namespace Seed23.Slab65632
open Seed23 Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false
theorem step0 : checkSeedRange seed 65632 32 = .ok () := unyes (by decide +kernel)
theorem visit0 : V 65633 32 = .ok () := unyes (by decide +kernel)
theorem step32 : checkSeedRange seed 65664 32 = .ok () := unyes (by decide +kernel)
theorem visit32 : V 65665 32 = .ok () := unyes (by decide +kernel)
theorem step64 : checkSeedRange seed 65696 32 = .ok () := unyes (by decide +kernel)
theorem visit64 : V 65697 32 = .ok () := unyes (by decide +kernel)
theorem step96 : checkSeedRange seed 65728 32 = .ok () := unyes (by decide +kernel)
theorem visit96 : V 65729 32 = .ok () := unyes (by decide +kernel)
theorem step128 : checkSeedRange seed 65760 32 = .ok () := unyes (by decide +kernel)
theorem visit128 : V 65761 32 = .ok () := unyes (by decide +kernel)
theorem step160 : checkSeedRange seed 65792 32 = .ok () := unyes (by decide +kernel)
theorem visit160 : V 65793 32 = .ok () := unyes (by decide +kernel)
theorem steps : ∀ n, 65632 ≤ n → n < 65824 → Step seed n := (steps_link (steps_link (checkSeedRange_sound 65632 32 step0) (steps_link (checkSeedRange_sound 65664 32 step32) (checkSeedRange_sound 65696 32 step64))) (steps_link (checkSeedRange_sound 65728 32 step96) (steps_link (checkSeedRange_sound 65760 32 step128) (checkSeedRange_sound 65792 32 step160))))
theorem visits : V 65633 192 = .ok () := (joinVisits (lo:=65633) (mid:=65729) (hi:=65825) (joinVisits (lo:=65633) (mid:=65665) (hi:=65729) visit0 (joinVisits (lo:=65665) (mid:=65697) (hi:=65729) visit32 visit64)) (joinVisits (lo:=65729) (mid:=65761) (hi:=65825) visit96 (joinVisits (lo:=65761) (mid:=65793) (hi:=65825) visit128 visit160)))
#print axioms steps
#print axioms visits
theorem combinedSteps
    (previous : ∀ n, 65568 ≤ n → n < 65632 → Step seed n) :
    ∀ n, 65568 ≤ n → n < 65824 → Step seed n :=
  steps_link previous steps

theorem combinedVisits (previous : V 65569 64 = .ok ()) : V 65569 256 = .ok () :=
  joinVisits (lo:=65569) (mid:=65633) (hi:=65825) previous visits

theorem checkedVscodeHead :
    seed 65568 = 319 ∧ seed (seed 65568) = 24 ∧
      65568 - seed (seed 65568)^2 = 64992 ∧ seed 64992 = 317 ∧ seed 65569 = 318 := by decide +kernel
theorem checkedVscodeNext :
    seed 65569 = 318 ∧ seed (seed 65569) = 19 ∧
      65569 - seed (seed 65569)^2 = 65208 ∧ seed 65208 = 319 ∧ seed 65570 = 320 := by decide +kernel

#print axioms combinedSteps
#print axioms combinedVisits
#print axioms checkedVscodeHead
#print axioms checkedVscodeNext
end Seed23.Slab65632
