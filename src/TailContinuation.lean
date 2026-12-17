import PrefixBridge

/-! # P7-II: legal-prefix induction and certified parent-time bounds -/
namespace Mr002FormalF1.TailContinuation
open Core
set_option autoImplicit false

/-- Only transitions *already generated* are constrained here. -/
def NoReturn (f : Nat → Nat) (B C n : Nat) : Prop :=
  ∀ t, B ≤ t → t < n → C + (f (f t))^2 ≤ t

/-- An old certificate row. Each field is an explicit trusted input here. -/
structure Snapshot (f : Nat → Nat) (B X L U d : Nat) : Prop where
  upper : ∀ t, t ≤ X → f t ≤ U
  lower : ∀ t, X ≤ t → t ≤ B → L ≤ f t
  inner : ∀ t, L ≤ t → t ≤ B → d ≤ f t

theorem Snapshot.transport {f g : Nat → Nat} {B X L U d : Nat}
    (h : Snapshot f B X L U d) (hX : X ≤ B) (hag : ∀ i ≤ B, g i = f i) :
    Snapshot g B X L U d where
  upper t ht := by rw [hag t (by omega)]; exact h.upper t ht
  lower t ha hb := by rw [hag t hb]; exact h.lower t ha hb
  inner t ha hb := by rw [hag t hb]; exact h.inner t ha hb

theorem cut_lower {f : Nat → Nat} {B C n o : Nat}
    (hf : Prefix f n) (hnr : NoReturn f B C n)
    (hold : ∀ t, C ≤ t → t ≤ B → o ≤ f t)
    (t : Nat) (hc : C ≤ t) (ht : t ≤ n) : o ≤ f t := by
  by_cases hB : t ≤ B
  · exact hold t hc hB
  · cases t with
    | zero => omega
    | succ k =>
      obtain ⟨p, hp, hv⟩ := hf.2 k (by omega)
      have hs := hnr k (by omega) (by omega)
      have hlow := cut_lower hf hnr hold p (by omega) (by omega)
      omega
termination_by t

theorem old_row_step_length {f : Nat → Nat} {B C n X L U d o : Nat}
    (hf : Prefix f n) (hs : Snapshot f B X L U d)
    (hcut : ∀ t, C ≤ t → t ≤ n → o ≤ f t)
    (hC : C ≤ B) (hL : L ≤ o) (hd : d ≤ o)
    (t : Nat) (hX : X ≤ t) (ht : t < n) :
    1+d^2 ≤ 1+(f (f t))^2 := by
  have ha : L ≤ f t := by
    by_cases htb : t ≤ B
    · exact hs.lower t hX htb
    · exact Nat.le_trans hL (hcut t (by omega) (by omega))
  have hb : d ≤ f (f t) := by
    by_cases hab : f t ≤ B
    · exact hs.inner (f t) ha hab
    · have hft := hf.bound t (by omega)
      exact Nat.le_trans hd (hcut (f t) (by omega) (by omega))
  exact Nat.add_le_add_left (by
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using Nat.mul_le_mul hb hb) 1

/-- A parent chain's last edge crossing X is charged only once.
    No product involving a truncated time difference is needed. -/
theorem scaled_node_bound {f : Nat → Nat} {n X U P : Nat}
    (hf : Prefix f n) (hold : ∀ t, t ≤ X → f t ≤ U)
    (hlen : ∀ t, X ≤ t → t < n → P ≤ 1+(f (f t))^2)
    (t : Nat) (hXt : X ≤ t) (ht : t ≤ n) :
    P*f t+X ≤ P*(U+1)+t := by
  by_cases hbelow : t ≤ X
  · have hb := Nat.mul_le_mul_left P (show f t ≤ U+1 from Nat.le_trans (hold t hbelow) (by omega))
    omega
  · cases t with
    | zero => omega
    | succ k =>
      obtain ⟨p, hp, hv⟩ := hf.2 k (by omega)
      have hpk : p ≤ k := by omega
      by_cases hpX : X ≤ p
      · have hrec := scaled_node_bound hf hold hlen p hpX (by omega)
        have hs := hlen k (by omega) (by omega)
        rw [hv, Nat.mul_add, Nat.mul_one]
        omega
      · have hb := Nat.mul_le_mul_left P (show f p+1 ≤ U+1 from by
          have hpu := hold p (by omega)
          omega)
        rw [hv]
        omega
termination_by t

theorem row_scaled {f : Nat → Nat} {B C n X L U d o : Nat}
    (hf : Prefix f n) (hs : Snapshot f B X L U d)
    (hcut : ∀ t, C ≤ t → t ≤ n → o ≤ f t)
    (hC : C ≤ B) (hL : L ≤ o) (hd : d ≤ o)
    (t : Nat) (hXt : X ≤ t) (ht : t ≤ n) :
    (1+d^2)*f t+X ≤ (1+d^2)*(U+1)+t :=
  scaled_node_bound hf hs.upper (old_row_step_length hf hs hcut hC hL hd) t hXt ht

/-- Compose the two exact scaled envelopes before introducing any rational notation. -/
theorem combine_scaled {b a n A C I O U V : Nat}
    (h₁ : I*b+A ≤ I*(U+1)+a) (h₂ : O*a+C ≤ O*(V+1)+n) :
    (O*I)*b+O*A+C ≤ (O*I)*(U+1)+O*(V+1)+n := by
  have hh := Nat.mul_le_mul_left O h₁
  simp only [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_one] at hh h₂ ⊢
  omega

/-- Extend only after obtaining a certificate guard for the current endpoint.
    The initial prefix and all earlier no-return inequalities are preserved. -/
theorem bounded_extend {seed : Nat → Nat} {B D C : Nat}
    (hseed : Prefix seed B) (hBD : B ≤ D)
    (guard : ∀ (f : Nat → Nat) (n : Nat), B ≤ n → n ≤ D →
      Prefix f n → (∀ i ≤ B, f i = seed i) → NoReturn f B C n →
      C + (f (f n))^2 ≤ n) :
    ∃ g : Nat → Nat, Prefix g (D+1) ∧
      (∀ i ≤ B, g i = seed i) ∧ NoReturn g B C (D+1) := by
  have hi (k : Nat) (hk : B+k ≤ D+1) :
      ∃ f : Nat → Nat, Prefix f (B+k) ∧
        (∀ i ≤ B, f i = seed i) ∧ NoReturn f B C (B+k) := by
    induction k with
    | zero =>
      refine ⟨seed, hseed, fun _ _ => rfl, ?_⟩
      intro t ht1 ht2
      omega
    | succ k ih =>
      obtain ⟨f, hf, hag, hnr⟩ := ih (by omega)
      let n := B+k
      have hsafe := guard f n (by change B ≤ B+k; omega) (by change B+k ≤ D; omega) hf hag hnr
      let g : Nat → Nat := fun i => if i = n+1 then f (n-(f (f n))^2)+1 else f i
      have hg : (∀ i ≤ n, g i = f i) ∧ Prefix g (n+1) :=
        hf.extendWith (show (f (f n))^2 ≤ n by omega)
      obtain ⟨hOld,hPre⟩ := hg
      refine ⟨g, hPre, ?_, ?_⟩
      · intro i hi
        exact (hOld i (by change i ≤ B+k; omega)).trans (hag i hi)
      · intro t ht1 ht2
        have ht3 : t ≤ n := by change t ≤ B+k; omega
        have hft := hf.bound t ht3
        have hb : g (g t) = f (f t) := by rw [hOld t ht3, hOld (f t) (by omega)]
        rw [hb]
        by_cases he : t = n
        · simpa [he] using hsafe
        · exact hnr t ht1 (by omega)
  have hh : B+(D+1-B)=D+1 := by omega
  simpa only [hh] using hi (D+1-B) (by omega)

#print axioms cut_lower
#print axioms old_row_step_length
#print axioms scaled_node_bound
#print axioms row_scaled
#print axioms combine_scaled
#print axioms bounded_extend

end Mr002FormalF1.TailContinuation
