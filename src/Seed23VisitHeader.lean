import Seed23

namespace Seed23.HeaderParts
open Seed23 Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false

theorem monoComplete (a : Array Nat) (tag : String) :
    ∀ lo span, (∀ i, lo ≤ i → i < lo + span → i + 1 < a.size → a[i]! ≤ a[i + 1]!) →
      checkMonotoneArray a lo span tag = .ok ()
  | lo, span, h => by
    unfold checkMonotoneArray
    split
    · rfl
    · split
      · by_cases hs : lo + 1 < a.size
        · have hv := h lo (Nat.le_refl lo) (by omega) hs
          have hv' : a[lo]! ≤ a[lo + 1]'hs := by
            simpa only [getElem!_pos a (lo + 1) hs] using hv
          simp [hs, hv']
        · simp [hs]
      · dsimp only
        rw [monoComplete a tag lo (span / 2) (fun i h1 h2 h3 => h i h1 (by omega) h3)]
        exact monoComplete a tag (lo + span / 2) (span - span / 2)
          (fun i h1 h2 h3 => h i (by omega) (by omega) h3)
termination_by _ span => span

/-- Linear traversal of the exact array payload via its List view. -/
def monotoneFrom : Nat → List Nat → Bool
  | _, [] => true
  | x, y :: ys => decide (x ≤ y) && monotoneFrom y ys

def monotoneList : List Nat → Bool
  | [] => true
  | x :: xs => monotoneFrom x xs

theorem monotoneFrom_sound : ∀ xs x, monotoneFrom x xs = true → (x :: xs).Pairwise (· ≤ ·)
  | [], _, _ => by simp
  | y :: ys, x, h => by
    have h' : x ≤ y ∧ monotoneFrom y ys = true := by
      simpa [monotoneFrom, Bool.and_eq_true] using h
    have hy := monotoneFrom_sound ys y h'.2
    refine List.pairwise_cons.mpr ⟨?_, hy⟩
    intro z hz
    rcases List.mem_cons.mp hz with he | hm
    · subst z
      exact h'.1
    · exact Nat.le_trans h'.1 (List.rel_of_pairwise_cons hy hm)

theorem monotoneList_sound : ∀ xs, monotoneList xs = true → xs.Pairwise (· ≤ ·)
  | [], _ => .nil
  | x :: xs, h => monotoneFrom_sound xs x h

theorem monoFromList (a : Array Nat) (tag : String)
    (h : monotoneList a.toList = true) :
    checkMonotoneArray a 0 a.size tag = .ok () := by
  apply monoComplete
  intro i _ _ hi
  have hi' : i < a.size := by omega
  have h₁ : i < a.toList.length := by simpa using hi'
  have h₂ : i + 1 < a.toList.length := by simpa using hi
  have hp := List.Pairwise.rel_getElem_of_lt h₁ h₂ (monotoneList_sound a.toList h) (Nat.lt_succ_self _)
  simpa [hi', hi] using hp

theorem headerFromParts (first lastLe : Array Nat)
    (hs : (first.size == 0 || lastLe.size != first.size) = false)
    (hz : (first[0]! != 0) = false)
    (hF : checkMonotoneArray first 0 first.size "first_monotone" = .ok ())
    (hL : checkMonotoneArray lastLe 0 lastLe.size "lastLe_monotone" = .ok ()) :
    checkVisitHeader first lastLe = .ok () := by
  simp only [checkVisitHeader, hs, hz, Bool.false_eq_true, ↓reduceIte, Bind.bind,
    Except.bind, hF, hL]
#print axioms monoComplete
#print axioms monotoneList_sound
#print axioms monoFromList
#print axioms headerFromParts

set_option maxRecDepth 4096 in
private theorem fMon : monotoneList fstA.toList = true := by rfl
set_option maxRecDepth 4096 in
private theorem lMon : monotoneList lastA.toList = true := by rfl

theorem masterVisitHeader : checkVisitHeader fstA lastA = .ok () :=
  headerFromParts fstA lastA (by decide +kernel) (by decide +kernel)
    (monoFromList fstA "first_monotone" fMon) (monoFromList lastA "lastLe_monotone" lMon)
#print axioms masterVisitHeader
end Seed23.HeaderParts
