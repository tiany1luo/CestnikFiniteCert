import WBLanes
import WBExtract
namespace Mr002F37WordBatch
set_option autoImplicit false
variable {α : Type} {xs : List α} {m f : α → Nat} {w j : Nat}

def wbSum (f : α → Nat) (xs : List α) : Nat := (xs.map f).sum
@[simp] theorem wb_nil (f : α → Nat) : wbSum f [] = 0 := rfl
@[simp] theorem wb_cons (f : α → Nat) (a : α) (as : List α) :
    wbSum f (a::as) = f a + wbSum f as := rfl

theorem wb_length (hm : ∀ g ∈ xs, m g ≤ 1) : wbSum m xs ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have ha := hm a (by simp)
    have ht := ih (fun g hg => hm g (List.mem_cons_of_mem _ hg))
    rw [wb_cons, List.length_cons]; omega

theorem wb_zero (h : wbSum m xs = 0) (hf : ∀ g ∈ xs, m g = 0 → f g = 0) :
    wbSum f xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [wb_cons] at h
    have ha := hf a (by simp) (by omega)
    have ht := ih (by omega) (fun g hg => hf g (List.mem_cons_of_mem _ hg))
    rw [wb_cons, ha, ht]

theorem wb_one (h : wbSum m xs = 1) :
    ∃ g ∈ xs, m g = 1 ∧ ∀ f : α → Nat, (∀ q ∈ xs, m q = 0 → f q = 0) → wbSum f xs = f g := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    rw [wb_cons] at h
    by_cases ha : m a = 0
    · obtain ⟨g,hg,hg1,hp⟩ := ih (by omega)
      refine ⟨g, List.mem_cons_of_mem _ hg, hg1, ?_⟩
      intro f hf
      rw [wb_cons, hf a (by simp) ha, Nat.zero_add]
      exact hp f (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    · refine ⟨a, by simp, by omega, ?_⟩
      intro f hf
      have ht : wbSum m as = 0 := by omega
      rw [wb_cons, wb_zero ht (f := f) (fun q hq => hf q (List.mem_cons_of_mem _ hq)), Nat.add_zero]

theorem wb_lanes (h : ∀ i, wbSum (fun g => laneAt w (f g) i) xs < 2^w) :
    ∀ j, laneAt w (wbSum f xs) j = wbSum (fun g => laneAt w (f g) j) xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [wb_cons] at h ⊢
    have ht := ih (by intro i; specialize h i; omega)
    intro j
    have hb : ∀ i, laneAt w (f a) i + laneAt w (wbSum f as) i < 2^w := by
      intro i; rw [ht]; exact h i
    rw [lane_add hb, ht]

def WBOff (w : Nat) (m f : α → Nat) (xs : List α) : Prop :=
  ∀ g ∈ xs, ∀ i, laneAt w (m g) i = 0 → laneAt w (f g) i = 0

theorem wb_partition (hlen : xs.length < 2^w) (hm : ∀ g ∈ xs, ∀ i, laneAt w (m g) i ≤ 1) :
    ∀ i, laneAt w (wbSum m xs) i = wbSum (fun g => laneAt w (m g) i) xs := by
  apply wb_lanes
  intro i
  exact Nat.lt_of_le_of_lt (wb_length (fun g hg => hm g hg i)) hlen

theorem wb_payload {b : Nat} (hb : 0 < b)
    (hc : ∀ i, wbSum (fun g => laneAt w (m g) i) xs ≤ 1)
    (hf : WBOff w m f xs)
    (hguard : ∀ g ∈ xs, ∀ i, laneAt w (m g) i = 1 → laneAt w (f g) i < b) :
    ∀ i, wbSum (fun g => laneAt w (f g) i) xs < b := by
  intro i
  have hz : ∀ g ∈ xs, laneAt w (m g) i = 0 → laneAt w (f g) i = 0 := fun g hg => hf g hg i
  by_cases h : wbSum (fun g => laneAt w (m g) i) xs = 0
  · rw [wb_zero h (f := fun g => laneAt w (f g) i) hz]; exact hb
  · obtain ⟨g,hg,hg1,hp⟩ := wb_one (m := fun g => laneAt w (m g) i) (xs := xs)
      (by have := hc i; omega)
    rw [hp (fun g => laneAt w (f g) i) hz]; exact hguard g hg i hg1

theorem wb_project (hc : ∀ i, wbSum (fun g => laneAt w (m g) i) xs ≤ 1)
    (hj : wbSum (fun g => laneAt w (m g) j) xs = 1) :
    ∃ g ∈ xs, laneAt w (m g) j = 1 ∧
      ∀ f : α → Nat, WBOff w m f xs → laneAt w (wbSum f xs) j = laneAt w (f g) j := by
  obtain ⟨g,hg,hg1,hp⟩ := wb_one hj
  refine ⟨g,hg,hg1,?_⟩
  intro f hf
  have hs := wb_payload (Nat.two_pow_pos w) hc hf (fun a _ i _ => lane_lt w (f a) i)
  rw [wb_lanes hs]; exact hp _ (fun q hq => hf q hq j)

namespace WBEnv
theorem total_fields (e : WBEnv) (gs : List BatchGroup) :
    (e.total gs).sumMs = wbSum BatchGroup.stepMask gs ∧
    (e.total gs).sumMv = wbSum BatchGroup.visitMask gs ∧
    (e.total gs).sumValMs = wbSum (fun g => g.val * g.stepMask) gs ∧
    (e.total gs).sumValMv = wbSum (fun g => g.val * g.visitMask) gs ∧
    (e.total gs).sumMaskedP = wbSum e.mp gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | cons g gs ih =>
    simp only [total,plusAcc,contribution,wb_cons, ih.1,ih.2.1,ih.2.2.1,ih.2.2.2.1,ih.2.2.2.2]
    simp
end WBEnv
#print axioms wb_project
end Mr002F37WordBatch