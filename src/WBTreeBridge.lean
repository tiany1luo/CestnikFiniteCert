import WBSound
import Cand47Reuse
namespace Mr002F37WordBatch
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F37SeedPilot
set_option autoImplicit false
def packedMaster (t : NTree) (h i : Nat) : Nat :=
  if i ≤ 100000 then Seed23.seed i else t.get i (12+h)

theorem packedMaster_old (t : NTree) (h : Nat) :
    ∀ i ≤ 100000, packedMaster t h i = Seed23.seed i :=
  fun i hi => ite_eq_left hi

theorem packedMaster_page (t : NTree) (h k word : Nat) (hh : 12+h < 32)
    (hk : k < 1 <<< h) (hout : 100000 < k*4096)
    (hp : subtreeAt t h k = packedBits 16 word 12) :
    ∀ j < 4096, packedMaster t h (k*4096+j) = laneAt 16 word j := by
  intro j hj
  unfold packedMaster
  rw [ite_eq_right (by omega)]
  have he := get_subtreeAt h 12 k j t hh hk hj
  rw [hp] at he
  exact he.trans (packedBits_lane 16 word 12 j hj)

#print axioms packedMaster_page
end Mr002F37WordBatch