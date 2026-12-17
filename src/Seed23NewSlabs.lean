import Seed23Slab65568
import Seed23Slab65632
namespace Seed23.NewSlabs
open Seed23 Mr002FormalF1.Core 
open Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
theorem checkedSteps : ∀ n, 65568 ≤ n → n < 65824 → Step seed n :=
  Slab65632.combinedSteps Slab65568.steps
theorem checkedVisits : V 65569 256 = .ok () :=
  Slab65632.combinedVisits Slab65568.visits
#print axioms checkedSteps
#print axioms checkedVisits
end Seed23.NewSlabs
