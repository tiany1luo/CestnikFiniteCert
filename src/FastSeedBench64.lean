import FastSeed
import Seed23
namespace FastSeedBench64
open Seed23 Mr002F23Long Mr002FormalF1.Core Mr002FormalF1.FiniteChecker
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
theorem steps : ∀ n, 65824 ≤ n → n < 65888 → Step seed n :=
  steps_of_scan (lo := 65824) (span := 64) (by decide +kernel)
theorem visits : checkVisitsEntries seed fstA lastA 65825 64 = .ok () :=
  visits_of_scan (by decide +kernel)
#print axioms steps
#print axioms visits
end FastSeedBench64
