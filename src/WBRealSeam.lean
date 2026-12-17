import WBSound
import Cand47Reuse
import WBDataPage25
import WBShard24
namespace WBRealSeam
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F37SeedPilot
open Mr002F37WordBatch Cand47Summary
set_option autoImplicit false
set_option maxRecDepth 8192

def seed (i : Nat) : Nat :=
  if i ≤ 100000 then Seed23.seed i
  else if i < 102400 then laneAt 16 WBDataPage24.pageData (i-98304)
  else laneAt 16 WBDataPage25.pageData (i-102400)

theorem old (i : Nat) (hi : i ≤ 100000) : seed i = Seed23.seed i := ite_eq_left hi

theorem prevScan :
    checkTreePrefixEq Seed23.seed 94208 4096 WBDataPage23.page 12 = true := by decide +kernel
theorem overlapScan :
    checkTreePrefixEq Seed23.seed 98304 1697 WBDataPage24.page 12 = true := by decide +kernel

theorem prev (j : Nat) (hj : j < 4096) :
    seed (94208+j) = laneAt 16 WBDataPage23.pageData j := by
  rw [old _ (by omega)]
  exact (checkTreePrefixEq_sound (by decide) (by decide) prevScan j hj).trans
    (packedBits_lane 16 WBDataPage23.pageData 12 j hj)

theorem cur (j : Nat) (hj : j < 4096) :
    seed (98304+j) = laneAt 16 WBDataPage24.pageData j := by
  by_cases hh : j < 1697
  · rw [old _ (by omega)]
    exact (checkTreePrefixEq_sound (by decide) (by decide) overlapScan j hh).trans
      (packedBits_lane 16 WBDataPage24.pageData 12 j hj)
  · unfold seed
    rw [ite_eq_right (by omega),ite_eq_left (by omega),show 98304+j-98304=j by omega]

def env24 : WBEnv := ⟨Cand47LowPrefix.lowTree,Cand47FastVisit.fTree,Cand47FastVisit.lTree,12,12,WBShard24.win⟩

theorem glue : env24.Binding seed fstA lastA 94208 := by
  refine ⟨Cand47Reuse.low_eq_of_eq old, Cand47FastVisit.fst_eq,Cand47FastVisit.lst_eq,
    fstA_size,lastA_size,rfl,prev,fun j h _ => cur j h,?_⟩
  intro _
  exact WBDataPage25.pageHead

theorem part :
    (∀ n, 100000 ≤ n → n < 102400 → Step seed n) ∧
    checkVisitsEntries seed fstA lastA 100001 2399 = .ok () :=
  WBEnv.window_sound env24 WBShard24.groups glue WBShard24.batchOk

theorem closedPrefix : Prefix seed 102400 := Cand47Reuse.prefix_join_of_eq old part.1

theorem edgeVisit : checkVisitsEntries seed fstA lastA 102400 1 = .ok () :=
  ok_of_isOkUnit (by decide +kernel)
theorem visits : checkVisits seed 102400 fstA lastA = .ok () := by
  apply visitsFromParts headerOK
  exact joinVisits (lo := 0) (mid := 102400) (hi := 102401)
    (joinVisits (lo := 0) (mid := 100001) (hi := 102400) (Cand47Reuse.visits_100001_of_eq old) part.2)
    edgeVisit

#print axioms prevScan
#print axioms overlapScan
#print axioms closedPrefix
#print axioms visits
end WBRealSeam