import Seed23
/-! Bounded positive checks on the same 16-bit master seed; no overlap with prior slabs. -/
namespace Seed23.Slab65568
open Seed23 Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false
theorem step0 : checkSeedRange seed 65568 32 = .ok () := unyes (by decide +kernel)
theorem visit0 : V 65569 32 = .ok () := unyes (by decide +kernel)
theorem step32 : checkSeedRange seed 65600 32 = .ok () := unyes (by decide +kernel)
theorem visit32 : V 65601 32 = .ok () := unyes (by decide +kernel)
theorem steps : ∀ n, 65568 ≤ n → n < 65632 → Step seed n := (steps_link (checkSeedRange_sound 65568 32 step0) (checkSeedRange_sound 65600 32 step32))
theorem visits : V 65569 64 = .ok () := (joinVisits (lo:=65569) (mid:=65601) (hi:=65633) visit0 visit32)
#print axioms steps
#print axioms visits
end Seed23.Slab65568
