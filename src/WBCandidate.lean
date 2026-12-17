import WBSound
namespace Mr002F37WordBatch
set_option autoImplicit false

/-- Trial witness generator only. All returned masks still pass through
    checkWordBatchWindow and its soundness theorem. No correctness of this
    generator is assumed there. -/
def candidateGroup16 (win : WordBatchWindow) (v : Nat) : BatchGroup :=
  let u := unitMaskRange 16 0 (2 ^ win.winExp)
  let top := 32768*u
  let s := win.curData + (32768-v)*u
  let m := ((Nat.land s top) - (Nat.land (s-u) top)) / 32768
  ⟨v, Nat.land m (unitMaskRange 16 win.stepLoOff win.stepHiOff),
      Nat.land m (unitMaskRange 16 win.visitLoOff win.visitHiOff)⟩
end Mr002F37WordBatch