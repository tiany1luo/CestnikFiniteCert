import F37SeedPageCore
import Seed23BatchClose
import Seed23BatchVisitJoinL2_0_100001
import Cand47Summary
import Cand47LowPrefix

namespace Cand47Reuse
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F37SeedPilot
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem oldFirstEqZip :
    listZipAll (· == ·) Seed23.fstA.toList Cand47Summary.fstA.toList = true := by
  decide +kernel

private theorem oldLastLeZip :
    listZipAll Nat.ble Seed23.lastA.toList Cand47Summary.lastA.toList = true := by
  decide +kernel

private theorem lowSeed23Scan :
    checkTreePrefixEq Seed23.seed 0 2221 Cand47LowPrefix.lowTree 12 = true := by
  decide +kernel

theorem low_eq_seed23 : ∀ v < 2221, Seed23.seed v = Cand47LowPrefix.lowTree.get v 12 := by
  have h := checkTreePrefixEq_sound (f := Seed23.seed) (base := 0) (cnt := 2221)
    (t := Cand47LowPrefix.lowTree) (h := 12) (by decide) (by decide) lowSeed23Scan
  intro v hv
  simpa only [Nat.zero_add] using h v hv

theorem low_eq_of_eq {a : Nat → Nat} (hEq : ∀ i ≤ 100000, a i = Seed23.seed i) :
    ∀ v < 2221, a v = Cand47LowPrefix.lowTree.get v 12 := by
  intro v hv
  rw [hEq v (by omega)]
  exact low_eq_seed23 v hv

theorem prefix_100000_of_eq {a : Nat → Nat} (hEq : ∀ i ≤ 100000, a i = Seed23.seed i) :
    Prefix a 100000 :=
  prefix_copy_core Seed23BatchClose.seed_prefix hEq

theorem prefix_join_of_eq {a : Nat → Nat} {U : Nat}
    (hEq : ∀ i ≤ 100000, a i = Seed23.seed i)
    (ext : ∀ n, 100000 ≤ n → n < U → Step a n) :
    Prefix a U :=
  prefix_join_core Seed23BatchClose.seed_prefix hEq ext

theorem visits_100001_of_eq {a : Nat → Nat} (hEq : ∀ i ≤ 100000, a i = Seed23.seed i) :
    checkVisitsEntries a Cand47Summary.fstA Cand47Summary.lastA 0 100001 = .ok () :=
  oldVisits_transport_core (S := 100000) Seed23BatchVisitJoinL2_0_100001.visits hEq
    (array_eq_array_of_zipEq oldFirstEqZip)
    (fun v hv => array_le_array_of_zipLe oldLastLeZip v
      (by
        have hsz : Seed23.fstA.size = Seed23.lastA.size := by decide +kernel
        rw [← hsz]
        exact hv))

#print axioms low_eq_seed23
#print axioms prefix_100000_of_eq
#print axioms prefix_join_of_eq
#print axioms visits_100001_of_eq
end Cand47Reuse
