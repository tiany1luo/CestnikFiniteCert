import HistoricalTailBridge
namespace Mr002FormalF1.FiniteChecker
set_option autoImplicit false
instance (side : Bool) (a b : Nat) : Decidable (shiftedNumeric side a b) := by
  cases side <;> unfold shiftedNumeric <;> infer_instance
private def seamClauses (side : Bool) (S l r d : Nat) (p c : Segment) : Prop :=
  S+d ≤ l ∧ c.leftX ≤ l ∧ r ≤ c.rightX ∧ p.leftX < l-d ∧
  l-d < p.rightX ∧ l ≤ p.rightX+d ∧ p.rightX+d < r ∧ c.leftX ≤ r-d ∧
  shiftedNumeric side (evalSegSide side c l) (evalSegSide side p (l-d)) ∧
  shiftedNumeric side (evalSegSide side c (p.rightX+d)) (evalSegSide side p p.rightX) ∧
  shiftedNumeric side (evalSegSide side c r) (evalSegSide side c (r-d))
instance (side : Bool) (S l r d : Nat) (p c : Segment) : Decidable (OneSeamWitness side S l r d p c) := by
  have hd : Decidable (seamClauses side S l r d p c) := by unfold seamClauses; infer_instance
  exact decidable_of_iff (seamClauses side S l r d p c) ⟨
    fun ⟨a,b,c,d,e,f,g,h,i,j,k⟩ => ⟨a,b,c,d,e,f,g,h,i,j,k⟩,
    fun w => ⟨w.zone, w.curLeft, w.curRight, w.parentLeft, w.parentBefore,
      w.toSeam, w.seamBefore, w.rightParent, w.atLeft, w.atSeam, w.atRight⟩⟩
inductive HistoricalLabel where
  | inSeed (value : Nat)
  | inRow (index : Nat) (data : Segment)
namespace HistoricalLabel
def value (side : Bool) (t : Nat) : HistoricalLabel → Nat
  | .inSeed v => v
  | .inRow _ data => if side then ceilDiv (evalSegSide true data t)
    else floorDiv (evalSegSide false data t)
def localOK (side : Bool) (S floor t : Nat) (first lastLe : Array Nat) : HistoricalLabel → Prop
  | .inSeed v => t ≤ S ∧ (if side then bisectRight first t - 1 = v
    else min (bisectLeft lastLe t) floor = v)
  | .inRow _ data => S < t ∧ data.leftX ≤ t ∧ t ≤ data.rightX
instance (side : Bool) (S floor t : Nat) (first lastLe : Array Nat) (w : HistoricalLabel) :
    Decidable (w.localOK side S floor t first lastLe) := by
  cases side <;> cases w <;> simp only [localOK, Bool.false_eq_true, ↓reduceIte] <;> infer_instance
def boundTo (segs : Array Segment) : HistoricalLabel → Prop
  | .inSeed _ => True
  | .inRow i data => i < segs.size ∧ segs[i]! = data
theorem read {S target H E seedFloor t : Nat} {segs : Array Segment}
    (hv : ValidSegs S target H E segs) {first lastLe : Array Nat} {side : Bool} {w : HistoricalLabel}
    (hlocal : w.localOK side S seedFloor t first lastLe) (hbind : w.boundTo segs)
    (hroot : floorDiv segs[0]!.g0 = seedFloor) :
    (if side then highValue S first segs t else lowValue S lastLe segs t) = w.value side t := by
  cases w with
  | inSeed v =>
    cases side
    · obtain ⟨hs, he⟩ := hlocal
      simpa only [Bool.false_eq_true, ↓reduceIte, value, lowValue, ite_eq_left hs, hroot] using he
    · obtain ⟨hs, he⟩ := hlocal
      simpa only [↓reduceIte, value, highValue, ite_eq_left hs] using he
  | inRow i dat =>
    obtain ⟨hi, hr⟩ := hbind
    obtain ⟨hs, hl, hu⟩ := hlocal
    have h := evalPoly_eq_evalSegSide hv side hi (by rwa [hr]) (by rwa [hr])
    rw [hr] at h
    have ht : ¬ t ≤ S := Nat.not_le_of_lt hs
    cases side
    · simp only [Bool.false_eq_true, ↓reduceIte, lowValue, ite_eq_right ht, h, value]
    · simp only [↓reduceIte, highValue, ite_eq_right ht, h, value]
end HistoricalLabel
structure HistoricalBlockData where
  prev : Segment
  cur : Segment
  loRef : HistoricalLabel
  hiRef : HistoricalLabel
theorem checkSingleBlock_rewrite {S target j lo hi d D : Nat}
    {first lastLe : Array Nat} {segs : Array Segment} {c : Segment}
    (hc : segs[j]! = c) (hLo : floorDiv c.g0 = lo)
    (hHi : ceilDiv (evalPoly true segs (min c.rightX target - 1)) = hi)
    (hD : 1 + highValue S first segs hi ^ 2 = D) (hd : 1 + lowValue S lastLe segs lo ^ 2 = d)
    (hlohi : lo ≤ hi) (hhic : hi ≤ c.leftX) (hdpos : 1 ≤ d) (hdD : d ≤ D) (hDc : D ≤ c.leftX+1)
    (hG : checkShiftSegment false S first lastLe segs j (c.leftX+1) (min c.rightX target) D = .ok ())
    (hF : checkShiftSegment true S first lastLe segs j (c.leftX+1) (min c.rightX target) d = .ok ()) :
    checkSingleBlock S target first lastLe segs j = .ok () := by
  unfold checkSingleBlock
  rw [hc]
  dsimp only
  rw [hLo, hHi, hD, hd]
  simp [hlohi, hhic, hdpos, hdD, hDc, hG, hF]
namespace HistoricalBlockData
def left (b : HistoricalBlockData) : Nat := b.cur.leftX + 1
def right (b : HistoricalBlockData) (target : Nat) : Nat := min b.cur.rightX target
def labelLo (b : HistoricalBlockData) : Nat := floorDiv b.cur.g0
def labelHi (b : HistoricalBlockData) (target : Nat) : Nat :=
  ceilDiv (evalSegSide true b.cur (b.right target - 1))
def shortest (b : HistoricalBlockData) : Nat := 1 + (b.loRef.value false b.labelLo)^2
def longest (b : HistoricalBlockData) (target : Nat) : Nat := 1 + (b.hiRef.value true (b.labelHi target))^2
def ok (b : HistoricalBlockData) (S target seedFloor : Nat) (first lastLe : Array Nat) : Prop :=
  b.left ≤ b.right target ∧
  b.loRef.localOK false S seedFloor b.labelLo first lastLe ∧
  b.hiRef.localOK true S seedFloor (b.labelHi target) first lastLe ∧
  b.labelLo ≤ b.labelHi target ∧ b.labelHi target ≤ b.cur.leftX ∧
  1 ≤ b.shortest ∧ b.shortest ≤ b.longest target ∧ b.longest target ≤ b.left ∧
  OneSeamWitness false S b.left (b.right target) (b.longest target) b.prev b.cur ∧
  OneSeamWitness true S b.left (b.right target) b.shortest b.prev b.cur
instance (b : HistoricalBlockData) (S target seedFloor : Nat) (first lastLe : Array Nat) :
    Decidable (b.ok S target seedFloor first lastLe) := by unfold ok; infer_instance
private theorem hiRead {b : HistoricalBlockData} {S target H E k : Nat}
    {segs : Array Segment} (hv : ValidSegs S target H E segs) (hk : k+1 < segs.size)
    (hc : segs[k+1]! = b.cur) (hclip : b.left ≤ b.right target) :
    ceilDiv (evalPoly true segs (b.right target - 1)) = b.labelHi target := by
  have hqt1 : b.cur.leftX ≤ b.right target - 1 := Nat.le_sub_of_add_le hclip
  have hqt2 : b.right target - 1 ≤ b.cur.rightX :=
    Nat.le_trans (Nat.sub_le ..) (Nat.min_le_left ..)
  have heval : evalPoly true segs (b.right target - 1) =
      evalSegSide true b.cur (b.right target - 1) := by
    have he := evalPoly_eq_evalSegSide hv true hk (by rwa [hc]) (by rwa [hc])
    rwa [hc] at he
  rw [heval]
  rfl
private theorem stepReadLo {b : HistoricalBlockData} {S target H E seedFloor : Nat}
    {segs : Array Segment} {first lastLe : Array Nat} (hv : ValidSegs S target H E segs)
    (hroot : floorDiv segs[0]!.g0 = seedFloor)
    (hlref : b.loRef.boundTo segs) (hw : b.loRef.localOK false S seedFloor b.labelLo first lastLe) :
    1 + lowValue S lastLe segs b.labelLo ^ 2 = b.shortest := by
  exact congrArg (fun n => 1+n^2)
    (HistoricalLabel.read (side := false) (t := b.labelLo) (w := b.loRef) hv hw hlref hroot)
private theorem stepReadHi {S target H E seedFloor t : Nat}
    {segs : Array Segment} {first lastLe : Array Nat} {w : HistoricalLabel}
    (hv : ValidSegs S target H E segs) (_hroot : floorDiv segs[0]!.g0 = seedFloor)
    (hhref : w.boundTo segs) (hw : w.localOK true S seedFloor t first lastLe) :
    1 + highValue S first segs t ^ 2 = 1 + (w.value true t)^2 := by
  cases w with
  | inSeed v =>
    have hs : t ≤ S := hw.1
    have he : bisectRight first t - 1 = v := hw.2
    simp only [highValue, ite_eq_left hs, HistoricalLabel.value, he]
  | inRow i data =>
    obtain ⟨hi, hr⟩ := hhref
    obtain ⟨hs, hl, hu⟩ := hw
    have he := evalPoly_eq_evalSegSide hv true hi (by rwa [hr]) (by rwa [hr])
    rw [hr] at he
    have hn : ¬ t ≤ S := Nat.not_le_of_lt hs
    simp only [highValue, ite_eq_right hn, HistoricalLabel.value, he, ↓reduceIte]
private theorem rebindWalk {b : HistoricalBlockData} {S target H E k d : Nat}
    {segs : Array Segment} {first lastLe : Array Nat} {side : Bool}
    (hv : ValidSegs S target H E segs) (hk : k+1 < segs.size)
    (hp : segs[k]! = b.prev) (hc : segs[k+1]! = b.cur)
    (w : OneSeamWitness side S b.left (b.right target) d b.prev b.cur) :
    checkShiftSegment side S first lastLe segs (k+1) b.left (b.right target) d = .ok () :=
  OneSeamWitness.realize hv side first lastLe hk (by simpa only [hp,hc] using w)
theorem realize {b : HistoricalBlockData} {S target H E seedFloor k : Nat}
    {segs : Array Segment} {first lastLe : Array Nat}
    (hv : ValidSegs S target H E segs) (hk : k+1 < segs.size)
    (hroot : floorDiv segs[0]!.g0 = seedFloor)
    (hp : segs[k]! = b.prev) (hc : segs[k+1]! = b.cur)
    (hloRef : b.loRef.boundTo segs) (hhiRef : b.hiRef.boundTo segs)
    (hw : b.ok S target seedFloor first lastLe) :
    checkSingleBlock S target first lastLe segs (k+1) = .ok () := by
  obtain ⟨hclip, hlocalLo, hlocalHi, hlohi, hhi, hpos, horder, hdom, hwG, hwF⟩ := hw
  exact checkSingleBlock_rewrite hc rfl (hiRead hv hk hc hclip)
    (stepReadHi (t := b.labelHi target) (w := b.hiRef) hv hroot hhiRef hlocalHi) (stepReadLo hv hroot hloRef hlocalLo)
    hlohi hhi hpos horder hdom (rebindWalk hv hk hp hc hwG) (rebindWalk hv hk hp hc hwF)
end HistoricalBlockData
#print axioms HistoricalBlockData.realize
end Mr002FormalF1.FiniteChecker
