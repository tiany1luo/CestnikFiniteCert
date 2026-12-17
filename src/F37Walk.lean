import HistoricalBlock

namespace Mr002FormalF1.F37
open FiniteChecker
set_option autoImplicit false

/-- A single node of the exact binary-search transcript. This also supports
    either allowable endpoint hit, rather than assuming strict interior. -/
theorem bin_hit {rows : Array Segment} {t lo hi : Nat}
    (h : lo < hi) (hL : rows[(lo+hi)/2]!.leftX ≤ t)
    (hR : t ≤ rows[(lo+hi)/2]!.rightX) :
    findSegBinAux rows t lo hi = some ((lo+hi)/2) := by
  unfold findSegBinAux
  simp only [h, dite_true, Nat.not_lt.mpr hL, Nat.not_lt.mpr hR, ↓reduceIte]

theorem bin_left {rows : Array Segment} {t lo hi k : Nat}
    (h : lo < hi) (hL : t < rows[(lo+hi)/2]!.leftX)
    (rest : findSegBinAux rows t lo ((lo+hi)/2) = some k) :
    findSegBinAux rows t lo hi = some k := by
  unfold findSegBinAux
  simpa only [h, dite_true, hL, ↓reduceIte] using rest

theorem bin_right {rows : Array Segment} {t lo hi k : Nat}
    (h : lo < hi) (hL : rows[(lo+hi)/2]!.leftX ≤ t)
    (hR : rows[(lo+hi)/2]!.rightX < t)
    (rest : findSegBinAux rows t ((lo+hi)/2+1) hi = some k) :
    findSegBinAux rows t lo hi = some k := by
  unfold findSegBinAux
  simpa only [h, dite_true, Nat.not_lt.mpr hL, hR, ↓reduceIte] using rest

theorem find_from_bin {rows : Array Segment} {t i : Nat}
    (hb : findSegBinAux rows t 0 rows.size = some i)
    (hi : i < rows.size) (hL : rows[i]!.leftX ≤ t) (hR : t ≤ rows[i]!.rightX) :
    findSeg rows t = some i := by
  unfold findSeg
  rw [hb]
  simp only [hi,hL,hR, decide_true, Bool.and_self, ↓reduceIte]

theorem walk_last {rows : Array Segment} {side : Bool} {j d r k t : Nat}
    (hk : k < rows.size) (h : r ≤ rows[k]!.rightX+d)
    (ha : checkShiftAt side rows d t = true)
    (hb : checkShiftAt side rows d r = true) :
    checkShiftWalk side rows j d r k t = .ok () := by
  unfold checkShiftWalk
  simp only [hk, ha, hb, Nat.min_eq_left h, Bool.not_true, beq_self_eq_true,
    Bool.false_eq_true, dite_true, ↓reduceIte]

theorem walk_next {rows : Array Segment} {side : Bool} {j d r k t u : Nat}
    (hk : k < rows.size) (hu : rows[k]!.rightX+d = u) (hur : u < r)
    (ha : checkShiftAt side rows d t = true)
    (hb : checkShiftAt side rows d u = true)
    (hr : checkShiftWalk side rows j d r (k+1) u = .ok ()) :
    checkShiftWalk side rows j d r k t = .ok () := by
  unfold checkShiftWalk
  have hne : (u == r) = false := by simp [Nat.ne_of_lt hur]
  simp only [hk, hu, Nat.min_eq_right (Nat.le_of_lt hur), ha, hb, hne,
    Bool.not_true, Bool.false_eq_true, dite_true, ↓reduceIte, hr]

def Junction (side : Bool) (S : Nat) (first lastLe : Array Nat) (rows : Array Segment)
    (l r d : Nat) : Prop :=
  l < S+d → if side then first.size ≤ ceilDiv (evalPoly true rows l)
    else floorDiv (evalPoly false rows (min r (S+d-1))) ≤
      min (bisectLeft lastLe (l-d)) (floorDiv rows[0]!.g0) + 1

theorem shift_from_walk {rows : Array Segment} {side : Bool}
    {S : Nat} {first lastLe : Array Nat} {j l r d a k : Nat}
    (hj : Junction side S first lastLe rows l r d)
    (ha : max l (S+d) = a) (har : a ≤ r)
    (hf : findSeg rows (a-d) = some k)
    (hw : checkShiftWalk side rows j d r
      (if a < r && a-d == rows[k]!.rightX then k+1 else k) a = .ok ()) :
    checkShiftSegment side S first lastLe rows j l r d = .ok () := by
  unfold checkShiftSegment
  by_cases h : l < S+d
  · have hj' := hj h
    cases side
    · change floorDiv (evalPoly false rows (min r (S+d-1))) ≤
        min (bisectLeft lastLe (l-d)) (floorDiv rows[0]!.g0) + 1 at hj'
      simpa [h, Nat.not_lt.mpr hj', ha, har, hf] using hw
    · change first.size ≤ ceilDiv (evalPoly true rows l) at hj'
      simpa [h, Nat.not_lt.mpr hj', ha, har, hf] using hw
  · cases side <;> simpa [h, ha, har, hf] using hw

theorem shift_junction_only {rows : Array Segment} {side : Bool}
    {S : Nat} {first lastLe : Array Nat} {j l r d : Nat}
    (hj : Junction side S first lastLe rows l r d)
    (hr : ¬ max l (S+d) ≤ r) :
    checkShiftSegment side S first lastLe rows j l r d = .ok () := by
  unfold checkShiftSegment
  by_cases h : l < S+d
  · have hj' := hj h
    cases side
    · change floorDiv (evalPoly false rows (min r (S+d-1))) ≤
        min (bisectLeft lastLe (l-d)) (floorDiv rows[0]!.g0) + 1 at hj'
      simp [h, Nat.not_lt.mpr hj', hr]
    · change first.size ≤ ceilDiv (evalPoly true rows l) at hj'
      simp [h, Nat.not_lt.mpr hj', hr]
  · cases side <;> simp [h, hr]

#print axioms find_from_bin
#print axioms walk_next
#print axioms shift_from_walk
#print axioms shift_junction_only
end Mr002FormalF1.F37
