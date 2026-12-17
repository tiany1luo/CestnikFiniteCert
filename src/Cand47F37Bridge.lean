import F37Structured
import Cand47Summary

namespace Cand47F37Bridge
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay Mr002FormalF1.F37
open MR002.Tail (B)
set_option autoImplicit false

private theorem headerElim {f l : Array Nat} (h : checkVisitHeader f l = .ok ()) :
    checkMonotoneArray f 0 f.size "first_monotone" = .ok () ∧
    checkMonotoneArray l 0 l.size "lastLe_monotone" = .ok () := by
  unfold checkVisitHeader at h
  dsimp only [Bind.bind, Except.bind] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · generalize hf : checkMonotoneArray f 0 f.size "first_monotone" = w at h
      cases w with
      | error _ => contradiction
      | ok u => cases u; exact ⟨rfl, h⟩

private theorem arrMonotone {ar : Array Nat} {s : String}
    (h : checkMonotoneArray ar 0 ar.size s = .ok ()) :
    ∀ {i j : Nat}, i ≤ j → j < ar.size → ar[i]! ≤ ar[j]! :=
  monotone_of_adj (fun k hk => checkMonotoneArray_sound ar s 0 ar.size h k
    (Nat.zero_le k) (by omega) hk)

theorem cand47Envelope {seedFn : Nat → Nat} {S endVal : Nat} {rows : Array Segment}
    (hp : Prefix seedFn S) (hSB : S ≤ B) (hSE : seedFn S = endVal)
    (hvis : checkVisitsEntries seedFn Cand47Summary.fstA Cand47Summary.lastA 0 (S + 1) = .ok ())
    (hv : ValidSegs S B 2220 endVal rows)
    (hb : ∀ j < rows.size, checkSingleBlock S B Cand47Summary.fstA Cand47Summary.lastA rows j = .ok ()) :
    ∃ a : Nat → Nat, Prefix a B ∧
      (∀ t, S ≤ t → t ≤ B →
        floorDiv (evalPoly false rows t) ≤ a t ∧ a t ≤ ceilDiv (evalPoly true rows t)) := by
  have hh := headerElim Cand47Summary.headerOK
  have hm : Cand47Summary.fstA.size - 1 = 2220 := by rw [Cand47Summary.fstA_size]
  have hv' : ValidSegs S B (Cand47Summary.fstA.size - 1) (seedFn S) rows := by
    rw [hm, hSE]; exact hv
  have hvp (i : Nat) (hi : i ≤ S) :
      seedFn i < Cand47Summary.fstA.size ∧ Cand47Summary.fstA[seedFn i]! ≤ i ∧ i ≤ Cand47Summary.lastA[seedFn i]! :=
    checkVisitsEntries_sound seedFn Cand47Summary.fstA Cand47Summary.lastA 0 (S + 1)
      hvis i (Nat.zero_le i) (by omega)
  exact certifiedEnvelope (S := S) (seedFn := seedFn)
    (first := Cand47Summary.fstA) (lastLe := Cand47Summary.lastA) (segs := rows)
    hp hSB (arrMonotone hh.1) (arrMonotone hh.2) hvp hv' hb

#print axioms cand47Envelope
end Cand47F37Bridge
