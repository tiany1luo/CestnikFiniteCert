import WordBatchCore
namespace Mr002F37WordBatch
open Mr002FormalF1.FiniteChecker
set_option autoImplicit false

def zAcc : BatchAcc := ⟨0,0,0,0,0⟩
def plusAcc (a b : BatchAcc) : BatchAcc :=
  ⟨a.sumMs+b.sumMs,a.sumMv+b.sumMv,a.sumValMs+b.sumValMs,a.sumValMv+b.sumValMv,a.sumMaskedP+b.sumMaskedP⟩
theorem plusAcc_assoc (a b c : BatchAcc) : plusAcc (plusAcc a b) c = plusAcc a (plusAcc b c) := by
  cases a; cases b; cases c; simp [plusAcc, Nat.add_assoc]
@[simp] theorem plusAcc_zero (a : BatchAcc) : plusAcc a zAcc = a := by cases a; simp [plusAcc,zAcc]

structure WBEnv where
  lowTree : NTree
  fTree : NTree
  lTree : NTree
  lowExp : Nat
  visitExp : Nat
  win : WordBatchWindow

namespace WBEnv
def len (e : WBEnv) : Nat := 2 ^ e.win.winExp
def R (e : WBEnv) : Nat := 2 ^ e.win.w
def P (e : WBEnv) : Nat := 2 ^ (e.win.w * e.len)
def prevP (e : WBEnv) : Nat := 2 ^ (e.win.w * e.win.prevLen)
def half (e : WBEnv) : Nat := 2 ^ (e.win.w - 1)
def st (e : WBEnv) : Nat := unitMaskRange e.win.w e.win.stepLoOff e.win.stepHiOff
def vt (e : WBEnv) : Nat := unitMaskRange e.win.w e.win.visitLoOff e.win.visitHiOff
def ext (e : WBEnv) : Nat := e.win.prevData + e.prevP * (e.win.curData + e.P * e.win.edgeNext)
def next (e : WBEnv) : Nat :=
  (e.win.curData / e.R) + e.win.edgeNext * 2 ^ (e.win.w * (e.len - 1))
def sd (e : WBEnv) : Nat := sliceRange e.win.w e.len e.win.curData e.win.stepLoOff e.win.stepHiOff
def vd (e : WBEnv) : Nat := sliceRange e.win.w e.len e.win.curData e.win.visitLoOff e.win.visitHiOff
def nd (e : WBEnv) : Nat := sliceRange e.win.w e.len e.next e.win.stepLoOff e.win.stepHiOff
def ft (e : WBEnv) (g : BatchGroup) : Nat := e.fTree.get g.val e.visitExp
def lt (e : WBEnv) (g : BatchGroup) : Nat := e.lTree.get g.val e.visitExp
def vLo (e : WBEnv) (g : BatchGroup) : Nat := if Nat.ble (e.ft g) e.win.curBase then 0 else e.ft g - e.win.curBase
def vHi (e : WBEnv) (g : BatchGroup) : Nat :=
  if Nat.blt (e.lt g) e.win.curBase then 0 else Nat.min e.len (e.lt g - e.win.curBase + 1)
def sq (e : WBEnv) (g : BatchGroup) : Nat :=
  let b := e.lowTree.get g.val e.lowExp
  b * b
def req (e : WBEnv) (g : BatchGroup) : Nat :=
  Nat.max (if Nat.blt e.win.curBase (e.sq g) then e.sq g - e.win.curBase else 0)
    (if Nat.blt e.win.prevLen (e.sq g) then e.sq g - e.win.prevLen else 0)
def pw (e : WBEnv) (g : BatchGroup) : Nat :=
  if Nat.ble (e.sq g) e.win.prevLen then
    (e.ext / 2 ^ (e.win.w * (e.win.prevLen - e.sq g))) % e.P
  else ((e.ext % e.P) * 2 ^ (e.win.w * (e.sq g - e.win.prevLen))) % e.P
def vp (e : WBEnv) (g : BatchGroup) : Bool :=
  if Nat.ble (e.vHi g) (e.vLo g) then g.visitMask == 0
  else (if e.vLo g == 0 then true else g.visitMask % 2 ^ (e.win.w * e.vLo g) == 0) &&
       (if e.vHi g == e.len then Nat.blt g.visitMask e.P else
         Nat.blt g.visitMask (2 ^ (e.win.w * e.vHi g)))
def gp (e : WBEnv) (g : BatchGroup) : Bool :=
  if Nat.ble e.len (e.req g) then false
  else if e.req g == 0 then true else g.stepMask % 2 ^ (e.win.w * e.req g) == 0
def mp (e : WBEnv) (g : BatchGroup) : Nat :=
  if g.stepMask == 0 then 0 else Nat.land (e.pw g) (g.stepMask * (e.R - 1))
def contribution (e : WBEnv) (g : BatchGroup) : BatchAcc :=
  ⟨g.stepMask,g.visitMask,g.val*g.stepMask,g.val*g.visitMask,e.mp g⟩
def total (e : WBEnv) : List BatchGroup → BatchAcc
  | [] => zAcc
  | g :: gs => plusAcc (e.contribution g) (e.total gs)

structure Facts (e : WBEnv) (g : BatchGroup) : Prop where
  labelR : g.val < e.R
  labelN : g.val < e.win.numVisits
  sShape : Nat.land g.stepMask e.st = g.stepMask
  vShape : Nat.land g.visitMask e.vt = g.visitMask
  visit : e.vp g = true
  guard : g.stepMask ≠ 0 → e.gp g = true

private theorem blt_true {x y : Nat} (h : Nat.blt x y = true) : x < y := by simp [Nat.blt] at h; omega
private theorem ble_true {x y : Nat} (h : Nat.ble x y = true) : x ≤ y := by simpa [Nat.ble] using h

theorem step_extract (e : WBEnv) (g : BatchGroup) (a b : BatchAcc)
    (h : checkGroupStep e.lowTree e.fTree e.lTree e.lowExp e.visitExp
      e.win.w e.len e.win.prevLen e.win.curBase e.win.numVisits
      e.R e.P e.st e.vt e.ext g a = some b) :
    e.Facts g ∧ b = plusAcc a (e.contribution g) := by
  change (if !( (Nat.blt g.val e.R && Nat.blt g.val e.win.numVisits) &&
      ((Nat.land g.stepMask e.st == g.stepMask) &&
        (Nat.land g.visitMask e.vt == g.visitMask))) then none
    else if !(e.vp g) then none
    else if g.stepMask == 0 then some ⟨a.sumMs, a.sumMv+g.visitMask,
      a.sumValMs, a.sumValMv+g.val*g.visitMask,a.sumMaskedP⟩
    else if !(e.gp g) then none
    else some ⟨a.sumMs+g.stepMask,a.sumMv+g.visitMask,
      a.sumValMs+g.val*g.stepMask,a.sumValMv+g.val*g.visitMask,
      a.sumMaskedP+Nat.land (e.pw g) (g.stepMask*(e.R-1))⟩) = some b at h
  split at h
  · contradiction
  · rename_i hh
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨⟨h1,h2⟩,h3,h4⟩ := hh
    split at h
    · contradiction
    · rename_i hv
      have hv' : e.vp g = true := by cases H : e.vp g <;> simp_all
      split at h
      · rename_i hg
        have hz : g.stepMask = 0 := of_decide_eq_true (by simpa using hg)
        cases h
        refine ⟨⟨blt_true h1,blt_true h2,h3,h4,hv', by simp [hz]⟩, ?_⟩
        simp [plusAcc, contribution, mp, hz]
      · rename_i hg
        have hz : g.stepMask ≠ 0 := by intro q; apply hg; simp [q]
        split at h
        · contradiction
        · rename_i hp
          have hp' : e.gp g = true := by cases H : e.gp g <;> simp_all
          cases h
          refine ⟨⟨blt_true h1,blt_true h2,h3,h4,hv', fun _ => hp'⟩, ?_⟩
          simp [plusAcc, contribution, mp, hz]

theorem groups_extract (e : WBEnv) (gs : List BatchGroup) (a b : BatchAcc)
    (h : checkGroupsAux e.lowTree e.fTree e.lTree e.lowExp e.visitExp
      e.win.w e.len e.win.prevLen e.win.curBase e.win.numVisits
      e.R e.P e.st e.vt e.ext a gs = some b) :
    (∀ g ∈ gs, e.Facts g) ∧ b = plusAcc a (e.total gs) := by
  induction gs generalizing a with
  | nil =>
    simp [checkGroupsAux] at h
    simp [total, h]
  | cons g gs ih =>
    simp only [checkGroupsAux] at h
    split at h
    · contradiction
    · rename_i c hc
      obtain ⟨hf,ha⟩ := step_extract e g a c hc
      obtain ⟨hfs,hb⟩ := ih c h
      refine ⟨?_,by rw [hb,ha,total,plusAcc_assoc]⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hf
      · exact hfs q hq

structure WindowFacts (e : WBEnv) (gs : List BatchGroup) : Prop where
  w2 : 2 ≤ e.win.w
  width : e.win.winExp < 32
  sLo : e.win.stepLoOff ≤ e.win.stepHiOff
  sHi : e.win.stepHiOff ≤ e.len
  vLo : e.win.visitLoOff ≤ e.win.visitHiOff
  vHi : e.win.visitHiOff ≤ e.len
  count : gs.length < e.R
  prevBound : e.win.prevData < e.prevP
  curBound : e.win.curData < e.P
  edgeBound : e.win.edgeNext < e.half
  prevTop : Nat.land e.win.prevData (e.half * unitMaskRange e.win.w 0 e.win.prevLen) = 0
  curTop : Nat.land e.win.curData (e.half * unitMaskRange e.win.w 0 e.len) = 0
  groups : ∀ g ∈ gs, e.Facts g
  sumMs : (e.total gs).sumMs = e.st
  sumMv : (e.total gs).sumMv = e.vt
  sumValMs : (e.total gs).sumValMs = e.sd
  sumValMv : (e.total gs).sumValMv = e.vd
  sumMaskedP : (e.total gs).sumMaskedP + e.st = e.nd

theorem window_extract (e : WBEnv) (gs : List BatchGroup)
    (h : checkWordBatchWindow e.lowTree e.fTree e.lTree e.lowExp e.visitExp e.win gs = true) :
    e.WindowFacts gs := by
  have hlen : ¬ (e.len == 0) = true := by
    simp [len, Nat.ne_of_gt (Nat.two_pow_pos _)]
  change (if !(Nat.ble 2 e.win.w && Nat.blt e.win.winExp 32) then false
    else if !(Nat.ble e.win.stepLoOff e.win.stepHiOff && Nat.ble e.win.stepHiOff e.len) then false
    else if !(Nat.ble e.win.visitLoOff e.win.visitHiOff && Nat.ble e.win.visitHiOff e.len) then false
    else if !(Nat.blt gs.length e.R) then false
    else if !(Nat.blt e.win.prevData e.prevP && Nat.blt e.win.curData e.P &&
      Nat.blt e.win.edgeNext e.half &&
      (Nat.land e.win.prevData (e.half * unitMaskRange e.win.w 0 e.win.prevLen) == 0) &&
      (Nat.land e.win.curData (e.half * unitMaskRange e.win.w 0 e.len) == 0)) then false
    else match checkGroupsAux e.lowTree e.fTree e.lTree e.lowExp e.visitExp
      e.win.w e.len e.win.prevLen e.win.curBase e.win.numVisits
      e.R e.P e.st e.vt e.ext zAcc gs with
    | none => false
    | some acc => (acc.sumMs == e.st) && (acc.sumMv == e.vt) &&
        (acc.sumValMs == e.sd) && (acc.sumValMv == e.vd) &&
        (acc.sumMaskedP + e.st == sliceRange e.win.w e.len
          (if e.len == 0 then 0 else e.next) e.win.stepLoOff e.win.stepHiOff)) = true at h
  simp only [if_neg hlen] at h
  split at h <;> first | contradiction | skip
  rename_i hw
  split at h <;> first | contradiction | skip
  rename_i hs
  split at h <;> first | contradiction | skip
  rename_i hv
  split at h <;> first | contradiction | skip
  rename_i hc
  split at h <;> first | contradiction | skip
  rename_i hb
  split at h <;> first | contradiction | skip
  rename_i res he
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at hw hs hv hc hb h
  obtain ⟨hgs, hr⟩ := groups_extract e gs zAcc res he
  have hz (a : BatchAcc) : plusAcc zAcc a = a := by cases a; simp [plusAcc,zAcc]
  rw [hr,hz] at h
  exact ⟨ble_true hw.1, blt_true hw.2, ble_true hs.1, ble_true hs.2,
    ble_true hv.1, ble_true hv.2, blt_true hc,
    blt_true hb.1.1.1.1, blt_true hb.1.1.1.2, blt_true hb.1.1.2, hb.1.2, hb.2,
    hgs, h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
end WBEnv
#print axioms WBEnv.window_extract
end Mr002F37WordBatch