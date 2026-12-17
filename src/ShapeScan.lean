import MasterChunk

namespace Mr002F23Master
open Mr002FormalF1.FiniteChecker
set_option autoImplicit false

def shapeScanFrom (row : Segment) : List Segment → Bool
  | [] => decide (CellFacts row)
  | x :: xs => decide (CellFacts row) && decide (SeamFacts row x) && shapeScanFrom x xs

def shapeScan : List Segment → Bool
  | [] => true
  | x :: xs => shapeScanFrom x xs

def ListShapes (xs : List Segment) : Prop :=
  ∀ j, j < xs.length → CellFacts xs[j]! ∧
    (j+1 < xs.length → SeamFacts xs[j]! xs[j+1]!)

theorem shapeScanFrom_sound : ∀ xs x, shapeScanFrom x xs = true → ListShapes (x :: xs)
  | [], x, h => by
    intro j hlt
    have hj : j = 0 := by simpa using hlt
    subst j
    simp only [shapeScanFrom, decide_eq_true_eq] at h
    exact ⟨by simpa using h, by simp⟩
  | y :: ys, x, h => by
    simp only [shapeScanFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have hs := shapeScanFrom_sound ys y h.2
    intro j hj
    cases j with
    | zero => exact ⟨by simpa using h.1.1, fun _ => by simpa using h.1.2⟩
    | succ j =>
      have h' : j < (y::ys).length := by simpa using hj
      obtain ⟨hc, hs⟩ := hs j h'
      refine ⟨by simpa using hc, ?_⟩
      intro he
      have he' : j + 1 < (y::ys).length := by simpa using he
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs he'

theorem shapeScan_sound (xs : List Segment) (h : shapeScan xs = true) : ListShapes xs := by
  cases xs with
  | nil => intro j hj; simp at hj
  | cons x xs => exact shapeScanFrom_sound xs x h

theorem shapes_of_scan {xs : Array Segment} (h : shapeScan xs.toList = true) :
    ShapesWithin xs 0 xs.size := by
  intro j _ hj
  have hlt : j < xs.size := by simpa using hj
  obtain ⟨hc, hs⟩ := shapeScan_sound xs.toList h j (by simpa using hlt)
  refine ⟨hlt, ?_, ?_⟩
  · simpa [hlt] using hc
  · intro hnext
    simpa [hlt, hnext] using hs (by simpa using hnext)

#print axioms shapes_of_scan
end Mr002F23Master
