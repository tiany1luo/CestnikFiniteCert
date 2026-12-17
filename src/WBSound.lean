import WBSums
import WBProjection
namespace Mr002F37WordBatch
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002F37SeedPilot
set_option autoImplicit false

namespace WBEnv
variable {e : WBEnv} {gs : List BatchGroup} {g : BatchGroup} {j : Nat}

theorem prevPow (e : WBEnv) : e.prevP = (2^e.win.w)^e.win.prevLen := by
  change (2:Nat)^(e.win.w*e.win.prevLen) = _; rw [Nat.pow_mul]
theorem curPow (e : WBEnv) : e.P = (2^e.win.w)^e.len := by
  change (2:Nat)^(e.win.w*e.len) = _; rw [Nat.pow_mul]
theorem half_pos (e : WBEnv) : 0 < e.half := Nat.two_pow_pos _
theorem half_lt (h : e.WindowFacts gs) : e.half < e.R := by
  have h' := h.w2
  exact Nat.pow_lt_pow_right (by decide) (by omega)
theorem R_double (h : e.WindowFacts gs) : e.R = 2 * e.half := by
  have h' := h.w2
  change (2:Nat)^e.win.w = 2 * 2^(e.win.w-1)
  rw [← Nat.pow_succ', show (e.win.w-1).succ = e.win.w by omega]
theorem shapeS (h : e.WindowFacts gs) (hg : g ∈ gs) (i : Nat) :
    laneAt e.win.w g.stepMask i ≤ 1 :=
  lane_shape (by have := h.w2; omega) ((h.groups g hg).sShape) i
theorem shapeV (h : e.WindowFacts gs) (hg : g ∈ gs) (i : Nat) :
    laneAt e.win.w g.visitMask i ≤ 1 :=
  lane_shape (by have := h.w2; omega) ((h.groups g hg).vShape) i
theorem activeS (h : e.WindowFacts gs) (hg : g ∈ gs) (ha : laneAt e.win.w g.stepMask j = 1) :
    e.win.stepLoOff ≤ j ∧ j < e.win.stepHiOff :=
  lane_active (by have := h.w2; omega) ((h.groups g hg).sShape) ha

theorem active_guard (h : e.Facts g) (ha : laneAt e.win.w g.stepMask j = 1) :
    e.sq g ≤ e.win.curBase + j ∧ e.sq g ≤ e.win.prevLen + j := by
  have hn : g.stepMask ≠ 0 := by intro zz; simp [zz] at ha
  have hr : e.req g ≤ j := by
    have hp := h.guard hn
    unfold gp at hp
    split at hp
    · contradiction
    · split at hp
      · rename_i he
        have z : e.req g = 0 := by simpa using he
        omega
      · have hmod : g.stepMask % 2^(e.win.w*e.req g) = 0 := by simpa using hp
        rw [Nat.pow_mul] at hmod
        exact lane_ge_iff_mod hmod ha
  have h1 : (if Nat.blt e.win.curBase (e.sq g) then e.sq g - e.win.curBase else 0) ≤ j := Nat.le_trans (Nat.le_max_left _ _) hr
  have h2 : (if Nat.blt e.win.prevLen (e.sq g) then e.sq g - e.win.prevLen else 0) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hr
  simp only [Nat.blt_eq] at h1 h2
  split at h1 <;> split at h2 <;> omega

theorem active_visit (h : e.Facts g) (ha : laneAt e.win.w g.visitMask j = 1) :
    e.ft g ≤ e.win.curBase + j ∧ e.win.curBase + j ≤ e.lt g := by
  have hp := h.visit
  unfold vp at hp
  split at hp
  · have z : g.visitMask = 0 := by simpa using hp
    simp [z] at ha
  · rename_i hn
    have hlohi : e.vLo g < e.vHi g := by simp only [Nat.ble_eq] at hn; omega
    simp only [Bool.and_eq_true] at hp
    have hlo : e.vLo g ≤ j := by
      have q := hp.1
      split at q
      · rename_i he
        have hz : e.vLo g = 0 := by simpa using he
        omega
      · have hm : g.visitMask % 2^(e.win.w*e.vLo g) = 0 := by simpa using q
        rw [Nat.pow_mul] at hm
        exact lane_ge_iff_mod hm ha
    have hhi : j < e.vHi g := by
      have q := hp.2
      apply lane_lt_of_bound _ ha
      split at q
      · rename_i he
        have hz : e.vHi g = e.len := by simpa using he
        rw [hz,← curPow]
        simp [Nat.blt] at q; omega
      · have hh : g.visitMask < 2^(e.win.w*e.vHi g) := by simp [Nat.blt] at q; omega
        rwa [Nat.pow_mul] at hh
    constructor
    · unfold vLo at hlo
      simp only [Nat.ble_eq] at hlo
      split at hlo <;> omega
    · unfold vHi at hhi
      simp only [Nat.blt_eq] at hhi
      split at hhi
      · omega
      · have hh := Nat.lt_of_lt_of_le hhi (Nat.min_le_right _ _)
        omega

theorem picked_parent (h : e.WindowFacts gs) (hg : g ∈ gs) (i : Nat) :
    laneAt e.win.w (e.mp g) i =
      if laneAt e.win.w g.stepMask i = 1 then laneAt e.win.w (e.pw g) i else 0 := by
  unfold mp
  split
  · rename_i he
    have z : g.stepMask = 0 := by simpa using he
    simp [z]
  · exact lane_select (shapeS h hg) _ _

theorem parent_proj (h : e.WindowFacts gs) (hg : g ∈ gs)
    (ha : laneAt e.win.w g.stepMask j = 1) :
    laneAt e.win.w (e.pw g) j =
      (if e.win.prevLen + j - e.sq g < e.win.prevLen then
        laneAt e.win.w e.win.prevData (e.win.prevLen + j - e.sq g)
      else laneAt e.win.w e.win.curData (e.win.prevLen + j - e.sq g - e.win.prevLen)) := by
  have hj := Nat.lt_of_lt_of_le (activeS h hg ha).2 h.sHi
  have hd := (active_guard (h.groups g hg) ha).2
  have hx := h.prevBound
  have hy := h.curBound
  rw [prevPow] at hx
  rw [curPow] at hy
  unfold pw
  simp only [Nat.ble_eq,curPow]
  change laneAt e.win.w (if e.sq g ≤ e.win.prevLen then
      (e.ext / 2^(e.win.w*(e.win.prevLen-e.sq g))) % (2^e.win.w)^e.len else
      ((e.ext % (2^e.win.w)^e.len) * 2^(e.win.w*(e.sq g-e.win.prevLen))) % (2^e.win.w)^e.len) j = _
  simp only [Nat.pow_mul]
  rw [lane_pWin _ _ hj hd, ext,prevPow,curPow,lane_ext hx hy (by omega)]

theorem parent_half (h : e.WindowFacts gs) (hg : g ∈ gs)
    (ha : laneAt e.win.w g.stepMask j = 1) : laneAt e.win.w (e.mp g) j < e.half := by
  have hj := Nat.lt_of_lt_of_le (activeS h hg ha).2 h.sHi
  rw [picked_parent h hg, if_pos ha, parent_proj h hg ha]
  split
  · exact lane_half (by have := h.w2; omega) (by assumption) h.prevTop
  · exact lane_half (by have := h.w2; omega) (by omega) h.curTop

theorem step_partition (h : e.WindowFacts gs) (i : Nat) :
    wbSum (fun g => laneAt e.win.w g.stepMask i) gs =
      if e.win.stepLoOff ≤ i ∧ i < e.win.stepHiOff then 1 else 0 := by
  rw [← wb_partition h.count (fun g hg j => shapeS h hg j), ← (total_fields e gs).1,
    h.sumMs]
  exact lane_unit (by have := h.w2; omega) _ _ _

theorem visit_partition (h : e.WindowFacts gs) (i : Nat) :
    wbSum (fun g => laneAt e.win.w g.visitMask i) gs =
      if e.win.visitLoOff ≤ i ∧ i < e.win.visitHiOff then 1 else 0 := by
  rw [← wb_partition h.count (fun g hg j => shapeV h hg j), ← (total_fields e gs).2.1,
    h.sumMv]
  exact lane_unit (by have := h.w2; omega) _ _ _

theorem step_count (h : e.WindowFacts gs) (i : Nat) :
    wbSum (fun g => laneAt e.win.w g.stepMask i) gs ≤ 1 := by
  rw [step_partition h]; split <;> omega
theorem visit_count (h : e.WindowFacts gs) (i : Nat) :
    wbSum (fun g => laneAt e.win.w g.visitMask i) gs ≤ 1 := by
  rw [visit_partition h]; split <;> omega

theorem mp_off (h : e.WindowFacts gs) : WBOff e.win.w BatchGroup.stepMask e.mp gs := by
  intro g hg i hz
  rw [picked_parent h hg,hz]
  simp

theorem next_payload (h : e.WindowFacts gs) (i : Nat) :
    laneAt e.win.w ((e.total gs).sumMaskedP + e.st) i =
      laneAt e.win.w (wbSum e.mp gs) i + laneAt e.win.w e.st i := by
  rw [(total_fields e gs).2.2.2.2]
  apply lane_add
  intro j
  have hm := wb_payload (half_pos e) (step_count h) (mp_off h)
    (fun g hg i hj => parent_half h hg hj)
  have comb : 2^e.win.w = 2*e.half := R_double h
  have pos := half_pos e
  have ht : laneAt e.win.w e.st j ≤ 1 := by
    unfold st
    rw [lane_unit (by have := h.w2; omega)]
    split <;> omega
  rw [wb_lanes (fun i => Nat.lt_trans (hm i) (half_lt h))]
  have hj := hm j
  omega

structure Binding (e : WBEnv) (a : Nat → Nat) (first last : Array Nat) (prevBase : Nat) : Prop where
  low : ∀ v < e.win.numVisits, a v = e.lowTree.get v e.lowExp
  fst : ∀ v < e.win.numVisits, first[v]! = e.fTree.get v e.visitExp
  lst : ∀ v < e.win.numVisits, last[v]! = e.lTree.get v e.visitExp
  fstSize : first.size = e.win.numVisits
  lstSize : last.size = e.win.numVisits
  prevAdd : prevBase + e.win.prevLen = e.win.curBase
  prev : ∀ j < e.win.prevLen, a (prevBase+j) = laneAt e.win.w e.win.prevData j
  cur : ∀ j < e.len, j ≤ e.win.stepHiOff ∨ j < e.win.visitHiOff →
    a (e.win.curBase+j) = laneAt e.win.w e.win.curData j
  edge : e.win.stepHiOff = e.len → a (e.win.curBase+e.len) = e.win.edgeNext

theorem step_sound (h : e.WindowFacts gs) {a : Nat → Nat} {first last : Array Nat} {prevBase : Nat}
    (b : e.Binding a first last prevBase) (lo : e.win.stepLoOff ≤ j) (hi : j < e.win.stepHiOff) :
    Step a (e.win.curBase+j) := by
  have hj := Nat.lt_of_lt_of_le hi h.sHi
  have hp := step_partition h j
  rw [if_pos ⟨lo,hi⟩] at hp
  obtain ⟨g,hg,ha,hproject⟩ := wb_project (step_count h) hp
  have hf := h.groups g hg
  have cv : a (e.win.curBase+j) = g.val := by
    rw [b.cur j hj (by omega), ← lane_slice e.win.w e.win.curData e.len lo hi]
    change laneAt e.win.w e.sd j = g.val
    rw [← h.sumValMs, (total_fields e gs).2.2.1]
    rw [hproject _ (fun q hq i hz => by
      rw [lane_mul_mask (h.groups q hq).labelR (shapeS h hq),hz,Nat.mul_zero])]
    rw [lane_mul_mask hf.labelR (shapeS h hg),ha,Nat.mul_one]
  have sqeq : a (a (e.win.curBase+j)) * a (a (e.win.curBase+j)) = e.sq g := by
    rw [cv, b.low g.val hf.labelN]; rfl
  have hguards := active_guard hf ha
  let t := e.win.curBase+j-e.sq g
  have hpval : laneAt e.win.w (e.pw g) j = a t := by
    rw [parent_proj h hg ha]
    have hs := b.prevAdd
    split
    · rename_i hlt
      have eq : t = prevBase+(e.win.prevLen+j-e.sq g) := by dsimp [t]; omega
      rw [eq,b.prev _ hlt]
    · rename_i hge
      have eq : t = e.win.curBase + (e.win.prevLen+j-e.sq g-e.win.prevLen) := by dsimp [t]; omega
      rw [eq,b.cur _ (by omega) (by omega)]
  have next1 : laneAt e.win.w e.next j = a (e.win.curBase+j+1) := by
    have hc := h.curBound
    rw [curPow] at hc
    have he := Nat.lt_trans h.edgeBound (half_lt h)
    unfold next R
    change laneAt e.win.w ((e.win.curData/2^e.win.w)+e.win.edgeNext*2^(e.win.w*(e.len-1))) j = _
    rw [Nat.pow_mul,lane_next hc he hj]
    split
    · rename_i hl
      rw [show e.win.curBase+j+1 = e.win.curBase+(j+1) by omega, b.cur _ hl (by omega)]
    · rename_i hn
      have hh := h.sHi
      rw [show e.win.curBase+j+1 = e.win.curBase+e.len by omega,b.edge (by omega)]
  have hnext : a (e.win.curBase+j+1) = a t+1 := by
    rw [← next1,← lane_slice e.win.w e.next e.len lo hi]
    change laneAt e.win.w e.nd j = _
    rw [← h.sumMaskedP,next_payload h,hproject _ (mp_off h),picked_parent h hg,
      if_pos ha,hpval]
    unfold st
    rw [lane_unit (by have := h.w2; omega),if_pos ⟨lo,hi⟩]
  exact ⟨t,by rw [← sqeq] at hguards; change t + (a (a (e.win.curBase+j)))^2 = _; rw [Nat.pow_two,sqeq]; dsimp [t]; omega,hnext⟩

theorem visit_sound (h : e.WindowFacts gs) {a : Nat → Nat} {first last : Array Nat} {prevBase : Nat}
    (b : e.Binding a first last prevBase) (lo : e.win.visitLoOff ≤ j) (hi : j < e.win.visitHiOff) :
    a (e.win.curBase+j) < first.size ∧ first[a (e.win.curBase+j)]! ≤ e.win.curBase+j ∧
      e.win.curBase+j ≤ last[a (e.win.curBase+j)]! := by
  have hj := Nat.lt_of_lt_of_le hi h.vHi
  have hp := visit_partition h j
  rw [if_pos ⟨lo,hi⟩] at hp
  obtain ⟨g,hg,ha,hproject⟩ := wb_project (visit_count h) hp
  have hf := h.groups g hg
  have cv : a (e.win.curBase+j) = g.val := by
    rw [b.cur j hj (Or.inr hi),← lane_slice e.win.w e.win.curData e.len lo hi]
    change laneAt e.win.w e.vd j = g.val
    rw [← h.sumValMv, (total_fields e gs).2.2.2.1]
    rw [hproject _ (fun q hq i hz => by
      rw [lane_mul_mask (h.groups q hq).labelR (shapeV h hq),hz,Nat.mul_zero])]
    rw [lane_mul_mask hf.labelR (shapeV h hg),ha,Nat.mul_one]
  rw [cv,b.fstSize,b.fst _ hf.labelN,b.lst _ hf.labelN]
  exact ⟨hf.labelN,active_visit hf ha⟩

theorem window_sound (e : WBEnv) (gs : List BatchGroup) {a : Nat → Nat}
    {first last : Array Nat} {prevBase : Nat}
    (b : e.Binding a first last prevBase)
    (h : checkWordBatchWindow e.lowTree e.fTree e.lTree e.lowExp e.visitExp e.win gs = true) :
    (∀ n, e.win.curBase+e.win.stepLoOff ≤ n → n < e.win.curBase+e.win.stepHiOff → Step a n) ∧
    checkVisitsEntries a first last (e.win.curBase+e.win.visitLoOff)
      (e.win.visitHiOff-e.win.visitLoOff) = .ok () := by
  have hw := window_extract e gs h
  refine ⟨?_,?_⟩
  · intro n nlo nhi
    have hs := step_sound hw b (j := n-e.win.curBase) (by omega) (by omega)
    simpa [show e.win.curBase+(n-e.win.curBase)=n by omega] using hs
  · apply entriesComplete
    intro n nlo nhi
    have hv := visit_sound hw b (j := n-e.win.curBase) (by omega) (by omega)
    simpa [show e.win.curBase+(n-e.win.curBase)=n by omega] using hv

end WBEnv
#print axioms WBEnv.window_sound
end Mr002F37WordBatch