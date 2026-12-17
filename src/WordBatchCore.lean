import F37SeedPageCore

/-!
  MR002-F37-WORD-BATCH (Part A - Hydrogen):
  Executable Lean 4.37.0-rc2 data structures and word-batch verification kernel.

  Status: Static Lean source prepared by Hydrogen WITHOUT running Lean.
  Pending: Kernel compilation, #print axioms audit, and soundness closure by Dot (Phase C).
-/
namespace Mr002F37WordBatch
open Mr002FormalF1.Core
open Mr002FormalF1.FiniteChecker
open Mr002FormalF1.ShardReplay
open Mr002F37SeedPilot
set_option autoImplicit false

/-- Grouped slot masks for a single value `val = a n`.
    `stepMask` and `visitMask` are kept strictly distinct (e.g., seam `100000` and tail `3800000`). -/
structure BatchGroup where
  val : Nat
  stepMask : Nat
  visitMask : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Window parameters and packed word payload (`prevBase + prevLen = curBase`). -/
structure WordBatchWindow where
  w : Nat
  winExp : Nat
  prevLen : Nat
  curBase : Nat
  prevData : Nat
  curData : Nat
  edgeNext : Nat
  numVisits : Nat
  stepLoOff : Nat
  stepHiOff : Nat
  visitLoOff : Nat
  visitHiOff : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Extract the `j`-th `w`-bit unsigned slot from `data`. -/
def laneAt (w data j : Nat) : Nat :=
  (data / Nat.pow 2 (w * j)) % Nat.pow 2 w

/-- Unit mask with `1` at the LSB of every `w`-bit slot `j ∈ [lo, hi)` (closed-form GMP arithmetic). -/
def unitMaskRange (w lo hi : Nat) : Nat :=
  if Nat.blt lo hi then
    let r := Nat.pow 2 w
    ((Nat.pow 2 (w * (hi - lo)) - 1) / (r - 1)) * Nat.pow 2 (w * lo)
  else 0

/-- Extract slots `[lo, hi)` shifted back into position `[lo, hi)` (zeros elsewhere). -/
def sliceRange (w winLen x lo hi : Nat) : Nat :=
  if Nat.blt lo hi then
    if (lo == 0) && (hi == winLen) then x
    else
      let loPow := Nat.pow 2 (w * lo)
      ((x / loPow) % Nat.pow 2 (w * (hi - lo))) * loPow
  else 0

/-- Accumulator over `groups`: `(sumMs, sumMv, sumValMs, sumValMv, sumMaskedP)`. -/
structure BatchAcc where
  sumMs : Nat
  sumMv : Nat
  sumValMs : Nat
  sumValMv : Nat
  sumMaskedP : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Check a single label group `(v, ms, mv)` and update batch accumulators. -/
def checkGroupStep
    (lowTree fTree lTree : NTree)
    (lowExp visitExp w winLen prevLen curBase numVisits : Nat)
    (r powWin stepTarget visitTarget extData : Nat)
    (g : BatchGroup) (acc : BatchAcc) : Option BatchAcc :=
  let v := g.val
  let ms := g.stepMask
  let mv := g.visitMask
  let rangeOk := Nat.blt v r && Nat.blt v numVisits
  let shapeOk := (Nat.land ms stepTarget == ms) && (Nat.land mv visitTarget == mv)
  if !(rangeOk && shapeOk) then none
  else
    let fv := fTree.get v visitExp
    let lv := lTree.get v visitExp
    let visLo := if Nat.ble fv curBase then 0 else fv - curBase
    let visHi := if Nat.blt lv curBase then 0 else Nat.min winLen (lv - curBase + 1)
    let visitOk :=
      if Nat.ble visHi visLo then mv == 0
      else
        let loOk := if visLo == 0 then true else (mv % Nat.pow 2 (w * visLo) == 0)
        let hiOk := if visHi == winLen then Nat.blt mv powWin else Nat.blt mv (Nat.pow 2 (w * visHi))
        loOk && hiOk
    if !visitOk then none
    else if ms == 0 then
      some {
        sumMs := acc.sumMs
        sumMv := acc.sumMv + mv
        sumValMs := acc.sumValMs
        sumValMv := acc.sumValMv + v * mv
        sumMaskedP := acc.sumMaskedP
      }
    else
      let b := lowTree.get v lowExp
      let d := b * b
      let reqBase := if Nat.blt curBase d then d - curBase else 0
      let reqPrev := if Nat.blt prevLen d then d - prevLen else 0
      let jReq := Nat.max reqBase reqPrev
      let guardOk :=
        if Nat.ble winLen jReq then false
        else if jReq == 0 then true
        else ms % Nat.pow 2 (w * jReq) == 0
      if !guardOk then none
      else
        let pWin :=
          if Nat.ble d prevLen then
            (extData / Nat.pow 2 (w * (prevLen - d))) % powWin
          else
            ((extData % powWin) * Nat.pow 2 (w * (d - prevLen))) % powWin
        let fullMask := ms * (r - 1)
        let maskedP := Nat.land pWin fullMask
        some {
          sumMs := acc.sumMs + ms
          sumMv := acc.sumMv + mv
          sumValMs := acc.sumValMs + v * ms
          sumValMv := acc.sumValMv + v * mv
          sumMaskedP := acc.sumMaskedP + maskedP
        }

def checkGroupsAux
    (lowTree fTree lTree : NTree)
    (lowExp visitExp w winLen prevLen curBase numVisits : Nat)
    (r powWin stepTarget visitTarget extData : Nat)
    (acc : BatchAcc) : List BatchGroup → Option BatchAcc
  | [] => some acc
  | g :: gs =>
    match checkGroupStep lowTree fTree lTree lowExp visitExp w winLen prevLen curBase numVisits
        r powWin stepTarget visitTarget extData g acc with
    | none => none
    | some acc' =>
      checkGroupsAux lowTree fTree lTree lowExp visitExp w winLen prevLen curBase numVisits
        r powWin stepTarget visitTarget extData acc' gs

/-- Main kernel-executable word-batch window verification predicate. -/
def checkWordBatchWindow
    (lowTree fTree lTree : NTree)
    (lowExp visitExp : Nat)
    (win : WordBatchWindow)
    (groups : List BatchGroup) : Bool :=
  let w := win.w
  let winLen := Nat.pow 2 win.winExp
  let prevLen := win.prevLen
  if !(Nat.ble 2 w && Nat.blt win.winExp 32) then false
  else if !(Nat.ble win.stepLoOff win.stepHiOff && Nat.ble win.stepHiOff winLen) then false
  else if !(Nat.ble win.visitLoOff win.visitHiOff && Nat.ble win.visitHiOff winLen) then false
  else
    let r := Nat.pow 2 w
    if !Nat.blt groups.length r then false
    else
      let halfR := Nat.pow 2 (w - 1)
      let powPrev := Nat.pow 2 (w * prevLen)
      let powWin := Nat.pow 2 (w * winLen)
      let topPrev := halfR * unitMaskRange w 0 prevLen
      let topCur := halfR * unitMaskRange w 0 winLen
      let boundsOk :=
        Nat.blt win.prevData powPrev &&
        Nat.blt win.curData powWin &&
        Nat.blt win.edgeNext halfR &&
        (Nat.land win.prevData topPrev == 0) &&
        (Nat.land win.curData topCur == 0)
      if !boundsOk then false
      else
        let stepTarget := unitMaskRange w win.stepLoOff win.stepHiOff
        let visitTarget := unitMaskRange w win.visitLoOff win.visitHiOff
        let extData := win.prevData + powPrev * (win.curData + powWin * win.edgeNext)
        let nextData :=
          if winLen == 0 then 0
          else (win.curData / r) + win.edgeNext * Nat.pow 2 (w * (winLen - 1))
        let curStepSlice := sliceRange w winLen win.curData win.stepLoOff win.stepHiOff
        let curVisitSlice := sliceRange w winLen win.curData win.visitLoOff win.visitHiOff
        let nextStepSlice := sliceRange w winLen nextData win.stepLoOff win.stepHiOff
        match checkGroupsAux lowTree fTree lTree lowExp visitExp w winLen prevLen win.curBase win.numVisits
            r powWin stepTarget visitTarget extData ⟨0, 0, 0, 0, 0⟩ groups with
        | none => false
        | some acc =>
          (acc.sumMs == stepTarget) &&
          (acc.sumMv == visitTarget) &&
          (acc.sumValMs == curStepSlice) &&
          (acc.sumValMv == curVisitSlice) &&
          (acc.sumMaskedP + stepTarget == nextStepSlice)

/-- Direct tree-to-word binding predicate (for reusing upstream `packed4` `NTree` pages). -/
def checkTreeWordEq (w : Nat) : Nat → NTree → Nat → Bool
  | 0, .leaf v, data => v == data % Nat.pow 2 w
  | h + 1, .node l r, data =>
    let halfPow := Nat.pow 2 (w * Nat.pow 2 h)
    checkTreeWordEq w h l (data % halfPow) && checkTreeWordEq w h r (data / halfPow)
  | _, _, _ => false

end Mr002F37WordBatch
