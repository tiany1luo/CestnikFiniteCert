import FiniteChecker
import ShardReplay
import SeedBatchCore
import Seed23

/-!
  Negative & boundary regression tests for `SeedBatchCore` on the `Seed23` (`S = 100000`) master:
  (1) Missing-slab gap rejection;
  (2) Count-preserving duplicate & overlap rejection;
  (3) Out-of-bounds seed transition (`n = 100000` accessing `100001`);
  (4) Missing terminal visit rejection (`[0, 100000)` missing `100000` vs `[0, 100001)`);
  (5) Wrong-master tamper rejection at seam (`65568`), earlier parent (`64960`), and terminal word (`100000`).
  Status: static Lean source deliverable; NOT yet kernel-compiled locally (pending Dot build).
-/
namespace Mr002F23SeedBatch.RejectTests
open Mr002FormalF1.Core
open Mr002FormalF1.FiniteChecker
open Mr002FormalF1.ShardReplay
open Mr002F23SeedBatch
open Seed23
set_option autoImplicit false

/-! ### 1. Gap Rejection -/

def gapStepChain : List (Nat × Nat) := [(0, 65504), (65824, 34176)]
def gapVisitChain : List (Nat × Nat) := [(0, 65504), (65505, 34496)]

theorem reject_step_gap_merge : mergeBalanced? gapStepChain = none := by
  decide +kernel

theorem reject_step_gap_complete : stepsComplete? 100000 gapStepChain = false := by
  decide +kernel

theorem reject_visit_gap : visitsComplete? 100000 gapVisitChain = false := by
  decide +kernel

theorem reject_seam_gap_generic : mergeAdj? (0, 65504) (65824, 34176) = none :=
  mergeAdj?_reject_gap (by decide)

/-! ### 2. Count-Preserving Duplicate & Overlap Rejection -/

/-- Same total count (`sum = 100000`), but `[0, 32)` is duplicated instead of `[32, 64)`. -/
def dupSameCountStepChain : List (Nat × Nat) := [(0, 32), (0, 32), (64, 99936)]

/-- Overlapping visits (`[0, 65568)` overlaps `[65504, 100001)`). -/
def overlapVisitChain : List (Nat × Nat) := [(0, 65568), (65504, 34497)]

theorem reject_step_dup_same_count :
    dupSameCountStepChain.length = 3 ∧ stepsComplete? 100000 dupSameCountStepChain = false := by
  decide +kernel

theorem reject_visit_overlap : mergeBalanced? overlapVisitChain = none := by
  decide +kernel

theorem reject_seam_dup_generic : mergeAdj? (0, 32) (0, 32) = none :=
  mergeAdj?_reject_dup_or_overlap (by decide)

/-! ### 3. Out-Of-Bounds Transition Index Rejection (`n = S` accesses `S + 1`) -/

theorem reject_step_oob_manifest : stepsComplete? 100000 [(0, 100001)] = false := by
  decide +kernel

private theorem step_at_100000_false : isOkUnit (checkSeedStep seed 100000) = false := by
  decide +kernel

theorem reject_step_at_100000 : checkSeedStep seed 100000 ≠ .ok () := by
  intro h; have hb := step_at_100000_false; rw [h] at hb; cases hb

/-! ### 4. Missing Terminal Visit Rejection (`[0, 100000)` vs `[0, 100001)`) -/

theorem reject_missing_last_visit : visitsComplete? 100000 [(0, 100000)] = false := by
  decide +kernel

theorem accept_full_visit_span : visitsComplete? 100000 [(0, 100001)] = true := by
  decide +kernel

/-! ### 5. Wrong-Master Tamper Rejection -/

def wrongMasterSeam (i : Nat) : Nat := if i = 65568 then seed i + 1 else seed i
def wrongMasterParent (i : Nat) : Nat := if i = 64960 then seed i + 1 else seed i
def wrongMasterTail (i : Nat) : Nat := if i = 100000 then seed i + 1 else seed i

private theorem wrongSeam_step_false : isOkUnit (checkSeedStep wrongMasterSeam 65567) = false := by
  decide +kernel

private theorem wrongParent_step_false : isOkUnit (checkSeedStep wrongMasterParent 65536) = false := by
  decide +kernel

private theorem wrongTail_step_false : isOkUnit (checkSeedStep wrongMasterTail 99999) = false := by
  decide +kernel

private theorem wrongSeam_bind_false :
    ([65567, 65568].all (fun i => wrongMasterSeam i == seed i)) = false := by
  decide +kernel

theorem reject_wrongMaster_seam : checkSeedStep wrongMasterSeam 65567 ≠ .ok () := by
  intro h; have hb := wrongSeam_step_false; rw [h] at hb; cases hb

theorem reject_wrongMaster_parent : checkSeedStep wrongMasterParent 65536 ≠ .ok () := by
  intro h; have hb := wrongParent_step_false; rw [h] at hb; cases hb

theorem reject_wrongMaster_tail : checkSeedStep wrongMasterTail 99999 ≠ .ok () := by
  intro h; have hb := wrongTail_step_false; rw [h] at hb; cases hb

theorem reject_wrongMaster_slice_binding :
    ¬(([65567, 65568].all (fun i => wrongMasterSeam i == seed i)) = true) := by
  rw [wrongSeam_bind_false]; decide

#print axioms reject_step_gap_merge
#print axioms reject_step_gap_complete
#print axioms reject_visit_gap
#print axioms reject_step_dup_same_count
#print axioms reject_visit_overlap
#print axioms reject_step_oob_manifest
#print axioms reject_step_at_100000
#print axioms reject_missing_last_visit
#print axioms reject_wrongMaster_seam
#print axioms reject_wrongMaster_parent
#print axioms reject_wrongMaster_tail
#print axioms reject_wrongMaster_slice_binding

end Mr002F23SeedBatch.RejectTests
