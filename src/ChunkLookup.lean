import Real23ShapeSample

namespace Mr002F23ChunkLookup
open Mr002FormalF1.FiniteChecker
open Mr002F23ShapeSample
set_option autoImplicit false

theorem getBang_append_left {α : Type} [Inhabited α]
    (xs ys : Array α) (i : Nat) (hi : i < xs.size) : (xs ++ ys)[i]! = xs[i]! := by
  have hm : i < (xs ++ ys).size := by rw [Array.size_append]; omega
  rw [getElem!_pos (xs ++ ys) i hm, getElem!_pos xs i hi]
  exact Array.getElem_append_left hi

theorem getBang_append_right {α : Type} [Inhabited α]
    (xs ys : Array α) (i : Nat) (hl : xs.size ≤ i)
    (hr : i - xs.size < ys.size) : (xs ++ ys)[i]! = ys[i - xs.size]! := by
  have hm : i < (xs ++ ys).size := by rw [Array.size_append]; omega
  rw [getElem!_pos (xs ++ ys) i hm, getElem!_pos ys (i - xs.size) hr]
  exact Array.getElem_append_right hl

/-- Lookup demonstration on two nonadjacent windows: not a valid polygon. -/
def demo : Array Segment := head ++ tail

theorem tail_row_via_lookup : demo[2]! = seg23_17608 := by
  unfold demo
  rw [getBang_append_right head tail 2 (by decide) (by decide)]
  rfl

theorem nonadjacent_concatenation_rejected : shapeCheck demo 1 1 = false := by
  decide +kernel

#print axioms getBang_append_left
#print axioms getBang_append_right
#print axioms tail_row_via_lookup
#print axioms nonadjacent_concatenation_rejected
end Mr002F23ChunkLookup
