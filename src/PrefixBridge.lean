/-
The Option recurrence definitions locally mirror Formal Conjectures for OEIS A399998.
Copyright 2026 The Formal Conjectures Authors.
Upstream source licensed under Apache-2.0; see THIRD_PARTY_NOTICES.md and licenses/Apache-2.0.txt.
-/

namespace Mr002FormalF1

namespace Core

/-- Additive transition matching `CestnikP6D.Step` (no truncated `Nat` subtraction). -/
def Step (a : Nat → Nat) (n : Nat) : Prop :=
  ∃ p : Nat, p + a (a n) ^ 2 = n ∧ a (n + 1) = a p + 1

/-- Finite legal prefix predicate matching `CestnikP6D.Prefix`. -/
def Prefix (a : Nat → Nat) (N : Nat) : Prop :=
  a 0 = 0 ∧ ∀ n < N, Step a n

theorem Prefix.restrict {a : Nat → Nat} {M N : Nat}
    (ha : Prefix a N) (h : M ≤ N) : Prefix a M :=
  ⟨ha.1, fun i hi => ha.2 i (Nat.lt_of_lt_of_le hi h)⟩

theorem Prefix.bound {a : Nat → Nat} {N : Nat} (ha : Prefix a N) :
    ∀ i ≤ N, a i ≤ i
  | 0, _ => Nat.le_of_eq ha.1
  | i + 1, hi => by
    obtain ⟨p, hp, hs⟩ := ha.2 i hi
    have hple : p ≤ i := by omega
    have ih := Prefix.bound ha p (Nat.le_trans hple (Nat.le_of_lt hi))
    omega
termination_by i => i

theorem Prefix.agree {a b : Nat → Nat} {N M : Nat}
    (ha : Prefix a N) (hb : Prefix b M) :
    ∀ i ≤ N, i ≤ M → a i = b i
  | 0, _, _ => ha.1.trans hb.1.symm
  | i + 1, ia, ib => by
    obtain ⟨p, hp, hs⟩ := ha.2 i ia
    obtain ⟨q, hq, ht⟩ := hb.2 i ib
    have hia : i ≤ N := Nat.le_of_lt ia
    have hib : i ≤ M := Nat.le_of_lt ib
    have hbi : a i ≤ i := Prefix.bound ha i hia
    have ei : a i = b i := Prefix.agree ha hb i hia hib
    have en : a (a i) = b (a i) :=
      Prefix.agree ha hb (a i) (Nat.le_trans hbi hia) (Nat.le_trans hbi hib)
    rw [ei] at en
    rw [ei, en] at hp
    have ep : p = q := Nat.add_right_cancel (hp.trans hq.symm)
    have hp_le : p ≤ i := by omega
    have hq_le : q ≤ i := by omega
    have epv : a p = b q := by
      rw [ep]
      exact Prefix.agree ha hb q (Nat.le_trans hq_le hia) (Nat.le_trans hq_le hib)
    rw [hs, ht, epv]
termination_by i => i

theorem Prefix.extendWith {a : Nat → Nat} {N : Nat}
    (ha : Prefix a N) (guard : a (a N) ^ 2 ≤ N) :
    let b : Nat → Nat := fun i => if i = N + 1 then a (N - a (a N) ^ 2) + 1 else a i
    (∀ i ≤ N, b i = a i) ∧ Prefix b (N + 1) := by
  intro b
  have hagree : ∀ i ≤ N, b i = a i := by
    intro i hi
    exact ite_eq_right (by omega)
  refine ⟨hagree, (hagree 0 (Nat.zero_le N)).trans ha.1, ?_⟩
  intro t ht
  by_cases hEq : t = N
  · subst hEq
    refine ⟨t - a (a t) ^ 2, ?_, ?_⟩
    · rw [hagree t (Nat.le_refl t), hagree (a t) (Prefix.bound ha t (Nat.le_refl t))]
      exact Nat.sub_add_cancel guard
    · have hple : t - a (a t) ^ 2 ≤ t := Nat.sub_le t _
      rw [hagree (t - a (a t) ^ 2) hple]
      exact ite_eq_left rfl
  · obtain ⟨p, hp, hs⟩ := ha.2 t (by omega)
    have ht_le : t ≤ N := by omega
    have hbi : a t ≤ t := Prefix.bound ha t ht_le
    have hp_le : p ≤ t := by omega
    refine ⟨p, ?_, ?_⟩
    · rw [hagree t ht_le, hagree (a t) (Nat.le_trans hbi ht_le)]
      exact hp
    · rw [hagree (t + 1) (by omega), hagree p (Nat.le_trans hp_le ht_le)]
      exact hs

theorem Prefix.extend {a : Nat → Nat} {N : Nat}
    (ha : Prefix a N) (guard : a (a N) ^ 2 ≤ N) :
    ∃ b : Nat → Nat, Prefix b (N + 1) :=
  ⟨_, (Prefix.extendWith ha guard).2⟩

end Core

namespace OptionMirror

open Core

/-- Local mirror of `OeisA399998.nextTerm` from pinned snapshot `3a3a61331eab83e486ac09b943742b60496a16e5`. -/
def nextTerm (xs : List Nat) : Option Nat := do
  let current ← xs.getLast?
  let inner ← xs[current]?
  let n := xs.length - 1
  if inner ^ 2 ≤ n then
    let earlier ← xs[n - inner ^ 2]?
    return earlier + 1
  else
    none

/-- Local mirror of `OeisA399998.extend`. -/
def extend (xs : List Nat) : Option (List Nat) :=
  (nextTerm xs).map fun value => xs ++ [value]

/-- Local mirror of `OeisA399998.prefixValues`. -/
def prefixValues : Nat → Option (List Nat)
  | 0 => some [0]
  | n + 1 => (prefixValues n).bind extend

/-- Local mirror of `OeisA399998.a`. -/
def a (n : Nat) : Option Nat := (prefixValues n).bind List.getLast?

theorem extend_length {xs ys : List Nat} (h : extend xs = some ys) :
    ys.length = xs.length + 1 := by
  cases hnext : nextTerm xs with
  | none => simp [extend, hnext] at h
  | some value =>
    simp [extend, hnext] at h
    rw [← h]
    simp

theorem prefix_values_length {n : Nat} {xs : List Nat} (h : prefixValues n = some xs) :
    xs.length = n + 1 := by
  induction n generalizing xs with
  | zero =>
    simp only [prefixValues, Option.some.injEq] at h
    rw [← h]
    rfl
  | succ n ih =>
    cases hprev : prefixValues n with
    | none => simp [prefixValues, hprev] at h
    | some ys =>
      have hnext : extend ys = some xs := by simpa [prefixValues, hprev] using h
      rw [extend_length hnext, ih hprev]

theorem prefix_values_failure_persists {n : Nat} (h : prefixValues n = none) :
    prefixValues (n + 1) = none := by
  simp [prefixValues, h]

private theorem list_getLast?_eq_getElem? {xs : List Nat} (hne : xs ≠ []) :
    xs.getLast? = xs[xs.length - 1]? := by
  cases xs with
  | nil => contradiction
  | cons x tl =>
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x tl)]
    rw [List.getLast_eq_getElem]
    have hlt : (x :: tl).length - 1 < (x :: tl).length := by simp
    rw [List.getElem?_eq_getElem hlt]

private theorem ofFn_snoc {N : Nat} (f : Nat → Nat) :
    (List.ofFn fun i : Fin (N + 1) => f i.1) ++ [f (N + 1)] =
      List.ofFn fun i : Fin (N + 2) => f i.1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_append, List.length_ofFn, List.length_singleton] at h1
    rw [List.getElem_ofFn]
    by_cases hlt : i < N + 1
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · have hi : i = N + 1 := by omega
      subst hi
      simp

/-- Forward bridge: any valid finite `Prefix f N` forces `prefixValues N` to succeed with `f`'s values. -/
theorem prefixValues_of_Prefix {f : Nat → Nat} {N : Nat} (hf : Prefix f N) :
    prefixValues N = some (List.ofFn fun i : Fin (N + 1) => f i.1) := by
  induction N with
  | zero =>
    simp [prefixValues, List.ofFn, Fin.foldr_succ, Fin.foldr_zero, hf.1]
  | succ n ih =>
    have hf_prev : Prefix f n := hf.restrict (Nat.le_succ n)
    rw [prefixValues, ih hf_prev, Option.bind_some]
    let xs : List Nat := List.ofFn fun i : Fin (n + 1) => f i.1
    change extend xs = some (List.ofFn fun i : Fin (n + 2) => f i.1)
    have hlen : xs.length = n + 1 := by simp [xs]
    have hne : xs ≠ [] := by
      intro he
      have : xs.length = 0 := by simp [he]
      omega
    have hlast : xs.getLast? = some (f n) := by
      rw [list_getLast?_eq_getElem? hne, hlen]
      simp only [Nat.add_sub_cancel]
      have hlt : n < xs.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      simp only [xs, List.getElem_ofFn]
    have hfn : f n ≤ n := Prefix.bound hf_prev n (Nat.le_refl n)
    have hcur : xs[f n]? = some (f (f n)) := by
      have hlt : f n < xs.length := by omega
      rw [List.getElem?_eq_getElem hlt]
      simp only [xs, List.getElem_ofFn]
    obtain ⟨p, hp, hs⟩ := hf.2 n (Nat.lt_succ_self n)
    have hguard : f (f n) ^ 2 ≤ n := by omega
    have hp_eq : n - f (f n) ^ 2 = p := by omega
    have hp_lt : p < xs.length := by omega
    have hearlier : xs[n - f (f n) ^ 2]? = some (f p) := by
      rw [hp_eq, List.getElem?_eq_getElem hp_lt]
      simp only [xs, List.getElem_ofFn]
    have hnext : nextTerm xs = some (f (n + 1)) := by
      simp only [nextTerm, Bind.bind, hlast, Option.bind_some, hcur,
        hlen, Nat.add_sub_cancel, hguard, ↓reduceIte, hearlier, Pure.pure, Option.some.injEq]
      exact hs.symm
    simp only [extend, hnext, Option.map_some]
    exact congrArg some (ofFn_snoc f)

/-- Public `OeisA399998.a n` equals `some (f n)` on the whole verified prefix `0..N`. -/
theorem a_eq_some_of_Prefix {f : Nat → Nat} {N n : Nat}
    (hf : Prefix f N) (hn : n ≤ N) :
    a n = some (f n) := by
  have hfn : Prefix f n := hf.restrict hn
  rw [a, prefixValues_of_Prefix hfn, Option.bind_some]
  let xs : List Nat := List.ofFn fun i : Fin (n + 1) => f i.1
  change xs.getLast? = some (f n)
  have hlen : xs.length = n + 1 := by simp [xs]
  have hne : xs ≠ [] := by
    intro he
    have : xs.length = 0 := by simp [he]
    omega
  rw [list_getLast?_eq_getElem? hne, hlen]
  have hlt : n < xs.length := by omega
  simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem hlt]
  simp only [xs, List.getElem_ofFn]

private theorem getElem?_append_left {xs ys : List Nat} {i : Nat} (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  have hlt : i < (xs ++ ys).length := Nat.lt_of_lt_of_le hi (by simp)
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hlt, List.getElem_append_left hi]

private theorem getD_eq_of_getElem?_some {xs : List Nat} {i v : Nat}
    (h : xs[i]? = some v) : xs.getD i 0 = v := by
  rw [List.getD_eq_getElem?_getD, h]
  rfl

/-- Backward bridge: if `prefixValues N = some xs`, then `xs` defines a genuine `Core.Prefix`. -/
theorem Prefix_of_prefixValues : ∀ {N : Nat} {xs : List Nat},
    prefixValues N = some xs → xs.length = N + 1 ∧ Prefix (fun i => xs.getD i 0) N
  | 0, xs, h => by
    simp only [prefixValues, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, ?_⟩
    intro n hn
    cases hn
  | n + 1, xs, h => by
    cases hprev : prefixValues n with
    | none => simp [prefixValues, hprev] at h
    | some ys =>
      have hext : extend ys = some xs := by simpa [prefixValues, hprev] using h
      obtain ⟨hlen_ys, hpre_ys⟩ := Prefix_of_prefixValues hprev
      cases hnext : nextTerm ys with
      | none => simp [extend, hnext] at hext
      | some v =>
        have hxs : ys ++ [v] = xs := by simpa [extend, hnext] using hext
        subst hxs
        have hne : ys ≠ [] := by
          intro he
          have : ys.length = 0 := by simp [he]
          omega
        have hlast_eq : ys.getLast? = ys[ys.length - 1]? := list_getLast?_eq_getElem? hne
        rw [hlen_ys, Nat.add_sub_cancel] at hlast_eq
        have hyn : n < ys.length := by omega
        have hcur_some : ys.getLast? = some (ys[n]) := by
          rw [hlast_eq, List.getElem?_eq_getElem hyn]
        simp only [nextTerm, hcur_some, Bind.bind, Option.bind_some,
          hlen_ys, Nat.add_sub_cancel] at hnext
        cases hinner : ys[ys[n]]? with
        | none => simp [hinner] at hnext
        | some inner =>
          simp only [hinner, Option.bind_some] at hnext
          split at hnext
          · rename_i hguard
            cases hearlier : ys[n - inner ^ 2]? with
            | none => simp [hearlier] at hnext
            | some earlier =>
              simp only [hearlier, Option.bind_some, Pure.pure, Option.some.injEq] at hnext
              have hv : v = earlier + 1 := hnext.symm
              have hinner_lt : ys[n] < ys.length := by
                cases Nat.lt_or_ge (ys[n]) ys.length with
                | inl hlt => exact hlt
                | inr hge =>
                  rw [List.getElem?_eq_none hge] at hinner
                  cases hinner
              have hearlier_lt : n - inner ^ 2 < ys.length := by omega
              have hagree : ∀ i ≤ n, (ys ++ [v]).getD i 0 = ys.getD i 0 := by
                intro i hi
                have hi_lt : i < ys.length := by omega
                simp only [List.getD_eq_getElem?_getD, getElem?_append_left hi_lt]
              have hlen_new : (ys ++ [v]).length = n + 2 := by simp [hlen_ys]
              refine ⟨hlen_new, ?_, ?_⟩
              · dsimp only
                rw [hagree 0 (Nat.zero_le n)]
                exact hpre_ys.1
              · intro t ht
                by_cases hEq : t = n
                · subst hEq
                  have hn_get : (ys ++ [v]).getD t 0 = ys[t] := by
                    rw [hagree t (Nat.le_refl t)]
                    exact getD_eq_of_getElem?_some (List.getElem?_eq_getElem hyn)
                  have hnn_get : (ys ++ [v]).getD ((ys ++ [v]).getD t 0) 0 = inner := by
                    rw [hn_get, hagree (ys[t]) (by omega)]
                    exact getD_eq_of_getElem?_some hinner
                  have hp_le : t - inner ^ 2 ≤ t := Nat.sub_le t _
                  have hp_get : (ys ++ [v]).getD (t - inner ^ 2) 0 = earlier := by
                    rw [hagree (t - inner ^ 2) hp_le]
                    exact getD_eq_of_getElem?_some hearlier
                  have hsucc_get : (ys ++ [v]).getD (t + 1) 0 = v := by
                    have hidx : (ys ++ [v])[t + 1]? = some v := by
                      have hteq : t + 1 = ys.length := hlen_ys.symm
                      rw [hteq]
                      simp
                    exact getD_eq_of_getElem?_some hidx
                  refine ⟨t - inner ^ 2, ?_, ?_⟩
                  · dsimp only
                    rw [hnn_get]
                    exact Nat.sub_add_cancel hguard
                  · dsimp only
                    rw [hsucc_get, hp_get, hv]
                · obtain ⟨p, hp, hs⟩ := hpre_ys.2 t (by omega)
                  have ht_le : t ≤ n := by omega
                  have hbt : ys.getD t 0 ≤ t := Prefix.bound hpre_ys t ht_le
                  have hp_le : p ≤ t := by omega
                  refine ⟨p, ?_, ?_⟩
                  · dsimp only
                    rw [hagree t ht_le, hagree (ys.getD t 0) (Nat.le_trans hbt ht_le)]
                    exact hp
                  · dsimp only
                    rw [hagree (t + 1) (by omega), hagree p (Nat.le_trans hp_le ht_le)]
                    exact hs
          · cases hnext

/-- If `OeisA399998.a N = some v`, there exists a genuine `Core.Prefix f N` agreeing everywhere on `0..N`. -/
theorem Prefix_of_a_some {N v : Nat} (h : a N = some v) :
    ∃ f : Nat → Nat, Prefix f N ∧ f N = v ∧ ∀ n ≤ N, a n = some (f n) := by
  cases hpre : prefixValues N with
  | none => simp [a, hpre] at h
  | some xs =>
    obtain ⟨hlen, hP⟩ := Prefix_of_prefixValues hpre
    have hlast : xs.getLast? = some v := by simpa [a, hpre] using h
    have hne : xs ≠ [] := by
      intro he
      have : xs.length = 0 := by simp [he]
      omega
    rw [list_getLast?_eq_getElem? hne, hlen, Nat.add_sub_cancel] at hlast
    have hN : (fun i => xs.getD i 0) N = v := getD_eq_of_getElem?_some hlast
    exact ⟨fun i => xs.getD i 0, hP, hN, fun n hn => a_eq_some_of_Prefix hP hn⟩

end OptionMirror

end Mr002FormalF1
