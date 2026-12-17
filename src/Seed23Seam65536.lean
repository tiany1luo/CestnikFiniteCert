import Seed23

/-! An additional bounded master-seed test across the top-level 65536 seam. -/
namespace Seed23.Seam65536
open Seed23 Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false

theorem leftSteps : checkSeedRange seed 65504 32 = .ok () := unyes (by decide +kernel)
#print axioms leftSteps
theorem rightSteps : checkSeedRange seed 65536 32 = .ok () := unyes (by decide +kernel)

theorem seamSteps : ∀ n, 65504 ≤ n → n < 65568 → Step seed n :=
  steps_link (checkSeedRange_sound 65504 32 leftSteps)
    (checkSeedRange_sound 65536 32 rightSteps)

theorem leftVisits : V 65504 32 = .ok () := unyes (by decide +kernel)
theorem rightVisits : V 65536 32 = .ok () := unyes (by decide +kernel)
theorem tipVisit : V 65568 1 = .ok () := unyes (by decide +kernel)
theorem seamVisits : V 65504 65 = .ok () :=
  joinVisits (lo:=65504) (mid:=65568) (hi:=65569)
    (joinVisits (lo:=65504) (mid:=65536) (hi:=65568) leftVisits rightVisits) tipVisit

#print axioms seamSteps
#print axioms seamVisits
theorem actualParent : 65536 - seed (seed 65536)^2 = 64960 := by decide +kernel
theorem parentEarlierLeaf : (65536 - seed (seed 65536)^2) / 128 < 65536 / 128 := by
  rw [actualParent]
  decide

def parentTamper (i : Nat) : Nat := if i = 64960 then seed i + 1 else seed i

private def tamperErr : CheckError :=
  { stage := .seed, blockId := 65536, constraint := "bad_seed_step", witness := 320 }

private theorem ofError {c : Except CheckError Unit} {e : CheckError}
    (h : (match c with | .error x => x == e | .ok _ => false) = true) :
    c = .error e := by
  cases c with
  | ok _ => cases h
  | error x => exact congrArg Except.error (eq_of_beq h)

theorem rejectParentTamper : checkSeedRange parentTamper 65536 32 = .error tamperErr :=
  ofError (by decide +kernel)

#print axioms actualParent
#print axioms parentEarlierLeaf
#print axioms rejectParentTamper
end Seed23.Seam65536
