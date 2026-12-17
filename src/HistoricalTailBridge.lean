import FiniteChecker
namespace Mr002FormalF1.FiniteChecker
set_option autoImplicit false

private theorem bin_find_strict {S target H E : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) {k t : Nat}
    (hl : segs[k]!.leftX < t) (hr : t < segs[k]!.rightX) :
    ∀ lo hi, lo ≤ k → k < hi → hi ≤ segs.size → findSegBinAux segs t lo hi = some k
  | lo, hi, hlo, hhi, hsize => by
    have hnonempty : lo < hi := by omega
    unfold findSegBinAux
    rw [dite_eq_left hnonempty]
    dsimp only
    let mid := (lo+hi)/2
    have hm : mid < hi := by dsimp [mid]; omega
    have hms : mid < segs.size := by omega
    have hks : k < segs.size := by omega
    change (if t < segs[mid]!.leftX then findSegBinAux segs t lo mid
      else if segs[mid]!.rightX < t then findSegBinAux segs t (mid+1) hi
      else some mid) = some k
    rcases Nat.lt_trichotomy mid k with hleft | heq | hright
    · have hml := (valid_chain_le hv (Nat.le_of_lt hleft) hks).2 hleft
      have hmidorder := valid_left_lt_right hv hms
      rw [ite_eq_right (by omega : ¬ t < segs[mid]!.leftX), ite_eq_left (by omega : segs[mid]!.rightX < t)]
      exact bin_find_strict hv hl hr (mid+1) hi (by omega) hhi hsize
    · rw [heq, ite_eq_right (by omega : ¬ t < segs[k]!.leftX), ite_eq_right (by omega : ¬ segs[k]!.rightX < t)]
    · have hmr := (valid_chain_le hv (Nat.le_of_lt hright) hms).2 hright
      rw [ite_eq_left (by omega : t < segs[mid]!.leftX)]
      exact bin_find_strict hv hl hr lo mid hlo hright (by omega)
termination_by lo hi => hi - lo

theorem findSeg_of_strict_interior {S target H E : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) {k t : Nat} (hk : k < segs.size)
    (hl : segs[k]!.leftX < t) (hr : t < segs[k]!.rightX) :
    findSeg segs t = some k := by
  unfold findSeg
  rw [bin_find_strict hv hl hr 0 segs.size (Nat.zero_le _) hk (Nat.le_refl _)]
  simp only [hk, Nat.le_of_lt hl, Nat.le_of_lt hr, decide_true, Bool.and_self, ↓reduceIte]

def shiftedNumeric (side : Bool) (here parent : Nat) : Prop :=
  if side then parent + SCALE ≤ here else here ≤ parent + SCALE

theorem checkShiftAt_of_rows {S target H E : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) (side : Bool) {cur par shift t : Nat}
    (hc : cur < segs.size) (hp : par < segs.size)
    (hcL : segs[cur]!.leftX ≤ t) (hcR : t ≤ segs[cur]!.rightX)
    (hpL : segs[par]!.leftX ≤ t-shift) (hpR : t-shift ≤ segs[par]!.rightX)
    (hne : shiftedNumeric side (evalSegSide side segs[cur]! t)
      (evalSegSide side segs[par]! (t-shift))) :
    checkShiftAt side segs shift t = true := by
  have hhere := evalPoly_eq_evalSegSide hv side hc hcL hcR
  have hpar := evalPoly_eq_evalSegSide hv side hp hpL hpR
  cases side
  · simpa only [shiftedNumeric, checkShiftAt, Bool.false_eq_true, ↓reduceIte, hhere, hpar, decide_eq_true_eq]
      using hne
  · simpa only [shiftedNumeric, checkShiftAt, ↓reduceIte, hhere, hpar, decide_eq_true_eq] using hne

theorem checkShiftSegment_one_seam {S target H E : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) (side : Bool) (first lastLe : Array Nat)
    {k left right shift : Nat}
    (hk : k+1 < segs.size) (hzone : S+shift ≤ left)
    (hpL : segs[k]!.leftX < left-shift) (hpR : left-shift < segs[k]!.rightX)
    (hleft : left ≤ segs[k]!.rightX + shift)
    (hseam : segs[k]!.rightX + shift < right)
    (hright : right ≤ segs[k+1]!.rightX + shift)
    (hl : checkShiftAt side segs shift left = true)
    (hm : checkShiftAt side segs shift (segs[k]!.rightX + shift) = true)
    (hr : checkShiftAt side segs shift right = true) :
    checkShiftSegment side S first lastLe segs (k+1) left right shift = .ok () := by
  have hks : k < segs.size := by omega
  have hfind := findSeg_of_strict_interior hv hks hpL hpR
  have hnot : ¬ left < S + shift := by omega
  have hle : left ≤ right := by omega
  have hne : (left - shift == segs[k]!.rightX) = false := by
    simp [Nat.ne_of_lt hpR]
  have hmid : min right (segs[k]!.rightX + shift) = segs[k]!.rightX + shift :=
    Nat.min_eq_right (Nat.le_of_lt hseam)
  have hneq : (segs[k]!.rightX + shift == right) = false := by
    simp [Nat.ne_of_lt hseam]
  have hwalk2 : checkShiftWalk side segs (k+1) shift right (k+1)
        (segs[k]!.rightX + shift) = .ok () := by
    unfold checkShiftWalk
    simp only [hk, hm, hr, Nat.min_eq_left hright, beq_self_eq_true, Bool.not_true,
      Bool.false_eq_true, dite_true, ↓reduceIte]
  have hwalk1 : checkShiftWalk side segs (k+1) shift right k left = .ok () := by
    unfold checkShiftWalk
    simp only [hks, hl, hm, hmid, hneq, hwalk2, Bool.not_true, Bool.false_eq_true, dite_true, ↓reduceIte]
  unfold checkShiftSegment
  simp [hnot, hle, hfind, hne, hwalk1, hzone]

theorem checkSingleBlock_of_checks {S target : Nat} {first lastLe : Array Nat}
    {segs : Array Segment} {j : Nat} :
    let s := segs[j]!.leftX
    let left := s+1
    let r := min segs[j]!.rightX target
    let lo := floorDiv segs[j]!.g0
    let hi := ceilDiv (evalPoly true segs (r-1))
    let shortest := 1 + lowValue S lastLe segs lo ^ 2
    let longest := 1 + highValue S first segs hi ^ 2
    lo ≤ hi → hi ≤ s → 1 ≤ shortest → shortest ≤ longest → longest ≤ left →
    checkShiftSegment false S first lastLe segs j left r longest = .ok () →
    checkShiftSegment true S first lastLe segs j left r shortest = .ok () →
    checkSingleBlock S target first lastLe segs j = .ok () := by
  dsimp only
  intro hlo hhi hpos horder hend hG hF
  simp [checkSingleBlock, hlo, hhi, hpos, horder, hend, hG, hF]

/-- Numeric data for an interior shift whose parent path crosses exactly one
translated boundary. Values refer to two rows, not the full array. -/
structure OneSeamWitness (side : Bool) (S left right shift : Nat) (prev cur : Segment) : Prop where
  zone : S + shift ≤ left
  curLeft : cur.leftX ≤ left
  curRight : right ≤ cur.rightX
  parentLeft : prev.leftX < left - shift
  parentBefore : left - shift < prev.rightX
  toSeam : left ≤ prev.rightX + shift
  seamBefore : prev.rightX + shift < right
  rightParent : cur.leftX ≤ right - shift
  atLeft : shiftedNumeric side (evalSegSide side cur left)
    (evalSegSide side prev (left-shift))
  atSeam : shiftedNumeric side (evalSegSide side cur (prev.rightX+shift))
    (evalSegSide side prev prev.rightX)
  atRight : shiftedNumeric side (evalSegSide side cur right)
    (evalSegSide side cur (right-shift))

theorem OneSeamWitness.realize {S target H E : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) (side : Bool) (first lastLe : Array Nat)
    {k left right shift : Nat} (hk : k+1 < segs.size)
    (w : OneSeamWitness side S left right shift segs[k]! segs[k+1]!) :
    checkShiftSegment side S first lastLe segs (k+1) left right shift = .ok () := by
  have hp : k < segs.size := by omega
  have hle : left ≤ right := Nat.le_trans w.toSeam (Nat.le_of_lt w.seamBefore)
  refine checkShiftSegment_one_seam hv side first lastLe hk w.zone w.parentLeft w.parentBefore
    w.toSeam w.seamBefore (Nat.le_trans w.curRight (Nat.le_add_right _ _)) ?_ ?_ ?_
  · exact checkShiftAt_of_rows hv side hk hp w.curLeft
      (Nat.le_trans hle w.curRight) (Nat.le_of_lt w.parentLeft)
      (Nat.le_of_lt w.parentBefore) w.atLeft
  · refine checkShiftAt_of_rows hv side hk hp (Nat.le_trans w.curLeft w.toSeam)
      (Nat.le_trans (Nat.le_of_lt w.seamBefore) w.curRight) ?_ ?_ ?_
    · rw [Nat.add_sub_cancel]
      exact Nat.le_of_lt (valid_left_lt_right hv hp)
    · rw [Nat.add_sub_cancel]
      exact Nat.le_refl _
    · rw [Nat.add_sub_cancel]
      exact w.atSeam
  · exact checkShiftAt_of_rows hv side hk hk (Nat.le_trans w.curLeft hle)
      w.curRight w.rightParent (Nat.le_trans (Nat.sub_le _ _) w.curRight) w.atRight

#print axioms OneSeamWitness.realize
end Mr002FormalF1.FiniteChecker
