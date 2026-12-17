import ChunkLookup
namespace Mr002F23Master
open Mr002FormalF1.FiniteChecker Mr002F23ChunkLookup
set_option autoImplicit false

theorem shape_append_tables {xs ys : Array Segment}
    (hx : 0 < xs.size) (hy : 0 < ys.size)
    (ax : ShapesWithin xs 0 xs.size) (ay : ShapesWithin ys 0 ys.size)
    (seam : SeamFacts xs[xs.size - 1]! ys[0]!) :
    ShapesWithin (xs ++ ys) 0 (xs ++ ys).size := by
  intro j _ hj
  have hj' : j < xs.size + ys.size := by simpa using hj
  refine ⟨by omega, ?_, ?_⟩
  · by_cases hl : j < xs.size
    · rw [getBang_append_left xs ys j hl]
      exact (ax j (by omega) (by omega)).2.1
    · rw [getBang_append_right xs ys j (by omega) (by omega)]
      exact (ay (j - xs.size) (by omega) (by omega)).2.1
  · intro hnext
    have hn' : j + 1 < xs.size + ys.size := by simpa using hnext
    by_cases hleft : j < xs.size
    · rw [getBang_append_left xs ys j hleft]
      by_cases hll : j + 1 < xs.size
      · rw [getBang_append_left xs ys (j+1) hll]
        exact (ax j (by omega) (by omega)).2.2 hll
      · rw [getBang_append_right xs ys (j+1) (by omega) (by omega)]
        have h1 : j = xs.size - 1 := by omega
        have h2 : j + 1 - xs.size = 0 := by omega
        rw [h2, h1]
        exact seam
    · rw [getBang_append_right xs ys j (by omega) (by omega),
          getBang_append_right xs ys (j+1) (by omega) (by omega)]
      have hyj : j + 1 - xs.size = (j - xs.size) + 1 := by omega
      rw [hyj]
      exact (ay (j - xs.size) (by omega) (by omega)).2.2 (by omega)

structure Chunk (rows : Array Segment) (n : Nat) (first last : Segment) : Prop where
  positive : 0 < n
  size_eq : rows.size = n
  head_eq : rows[0]! = first
  last_eq : rows[n-1]! = last
  shapes : ShapesWithin rows 0 rows.size

theorem Chunk.join {xs ys : Array Segment} {m n : Nat} {a b c d : Segment}
    (cx : Chunk xs m a b) (cy : Chunk ys n c d)
    (hseam : SeamFacts b c) :
    Chunk (xs ++ ys) (m+n) a d := by
  have hx : 0 < xs.size := by rw [cx.size_eq]; exact cx.positive
  have hy : 0 < ys.size := by rw [cy.size_eq]; exact cy.positive
  have hjoin : SeamFacts xs[xs.size - 1]! ys[0]! := by
    simpa only [cx.size_eq, cx.last_eq, cy.head_eq] using hseam
  refine ⟨by have := cx.positive; omega,
    by rw [Array.size_append,cx.size_eq,cy.size_eq],
    ?_, ?_, shape_append_tables hx hy cx.shapes cy.shapes hjoin⟩
  · rw [getBang_append_left xs ys 0 hx, cx.head_eq]
  · rw [getBang_append_right xs ys (m+n-1) (by rw [cx.size_eq]; have := cy.positive; omega)
        (by rw [cx.size_eq,cy.size_eq]; have := cy.positive; omega)]
    have hi : m+n-1-xs.size = n-1 := by rw [cx.size_eq]; have := cy.positive; omega
    rw [hi, cy.last_eq]

theorem valid_of_chunk {rows : Array Segment} {n S target H E : Nat} {a b : Segment}
    (c : Chunk rows n a b)
    (hS : a.leftX = S) (hG : a.g0 ≤ E * SCALE) (hF : H * SCALE ≤ a.f0)
    (hL : b.leftX < target) (hR : target ≤ b.rightX) :
    ValidSegs S target H E rows := by
  apply valid_of_shapes (by rw [c.size_eq]; exact c.positive) <;>
    first | exact c.shapes | simpa only [c.head_eq, c.size_eq, c.last_eq] using hS |
      simpa only [c.head_eq, c.size_eq, c.last_eq] using hG |
      simpa only [c.head_eq, c.size_eq, c.last_eq] using hF |
      simpa only [c.head_eq, c.size_eq, c.last_eq] using hL |
      simpa only [c.head_eq, c.size_eq, c.last_eq] using hR

#print axioms Chunk.join
#print axioms valid_of_chunk
end Mr002F23Master
