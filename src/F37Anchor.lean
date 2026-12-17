import F37Structured
import HistoricalBlock

namespace Mr002FormalF1.F37
open FiniteChecker
set_option autoImplicit false

/-- Numeric rounding is performed on one bound row. The exact symbolic
    interpolation lemma carries it to the same validated master used for geometry. -/
theorem anchorCeil {S B H E k t U : Nat} {rows : Array Segment} {row : Segment}
    (hv : ValidSegs S B H E rows) (hk : k < rows.size) (eq : rows[k]! = row)
    (hL : row.leftX ≤ t) (hR : t ≤ row.rightX)
    (hn : ceilDiv (evalSegSide true row t) ≤ U) :
    ceilDiv (evalPoly true rows t) ≤ U := by
  rw [evalPoly_eq_evalSegSide hv true hk (by rwa [eq]) (by rwa [eq]), eq]
  exact hn

theorem anchorFloor {S B H E k t L : Nat} {rows : Array Segment} {row : Segment}
    (hv : ValidSegs S B H E rows) (hk : k < rows.size) (eq : rows[k]! = row)
    (hL : row.leftX ≤ t) (hR : t ≤ row.rightX)
    (hn : L ≤ floorDiv (evalSegSide false row t)) :
    L ≤ floorDiv (evalPoly false rows t) := by
  rw [evalPoly_eq_evalSegSide hv false hk (by rwa [eq]) (by rwa [eq]), eq]
  exact hn

#print axioms anchorCeil
#print axioms anchorFloor
end Mr002FormalF1.F37
