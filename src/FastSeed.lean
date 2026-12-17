import ShardReplay

namespace Mr002F23Long
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false

def stepBool (a : Nat → Nat) (n : Nat) : Bool :=
  let cur := a n
  let d := (a cur) ^ 2
  decide (cur ≤ n) && decide (d ≤ n) && (a (n+1) == a (n-d) + 1)

def visitBool (a : Nat → Nat) (first lastLe : Array Nat) (i : Nat) : Bool :=
  let v := a i
  decide (v < first.size) && decide (first[v]! ≤ i) && decide (i ≤ lastLe[v]!)

def scan (f : Nat → Bool) (lo span : Nat) : Bool :=
  (List.range span).all (fun i => f (lo+i))

theorem scan_sound {f : Nat → Bool} {lo span : Nat} (h : scan f lo span = true)
    {n : Nat} (hl : lo ≤ n) (hn : n < lo+span) : f n = true := by
  have hh := List.all_eq_true.mp h (n-lo) (List.mem_range.mpr (by omega))
  have eq : lo+(n-lo) = n := by omega
  simpa only [eq] using hh

theorem stepBool_sound {a : Nat → Nat} {n : Nat}
    (h : stepBool a n = true) : Step a n := by
  simp only [stepBool, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨n - a (a n) ^ 2, by omega, h.2⟩

theorem steps_of_scan {a : Nat → Nat} {lo span : Nat}
    (h : scan (stepBool a) lo span = true) :
    ∀ n, lo ≤ n → n < lo+span → Step a n :=
  fun _ hl hr => stepBool_sound (scan_sound h hl hr)

theorem visits_of_scan {a : Nat → Nat} {first lastLe : Array Nat} {lo span : Nat}
    (h : scan (visitBool a first lastLe) lo span = true) :
    checkVisitsEntries a first lastLe lo span = .ok () := by
  apply entriesComplete
  intro i hlo hhi
  have hi := scan_sound h hlo hhi
  simp only [visitBool, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact ⟨hi.1.1, hi.1.2, hi.2⟩

#print axioms steps_of_scan
#print axioms visits_of_scan
end Mr002F23Long