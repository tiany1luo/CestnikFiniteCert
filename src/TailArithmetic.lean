import Std

/-! Integer arithmetic for MR002 P7-II §5. The prefix data and upper bounds
are inputs to this file; no global recurrence is assumed. -/

namespace MR002.Tail

/-- Equivalent to a strictly positive margin K²(t-C) - (t+L)² over the integers. -/
def Margin (C K L t : Nat) : Prop := K^2 * C + (t+L)^2 + 1 ≤ K^2 * t

/-- Weighted chord identity with a nonnegative quadratic remainder.
Writing n = lo + x and hi = n + y avoids all truncated subtractions. -/
private theorem chord (q L lo x y : Nat) :
    (x+y) * (q + (lo+x+L)^2 + 1) + x*y*(x+y) =
    y * (q + (lo+L)^2 + 1) + x * (q + (lo+x+y+L)^2 + 1) := by
  grind only

theorem interpolate {C K L lo n hi : Nat} (hlo : lo ≤ n) (hhi : n ≤ hi)
    (left : Margin C K L lo) (right : Margin C K L hi) : Margin C K L n := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hlo
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hhi
  by_cases hx : x = 0
  · subst x
    exact left
  have hxy : 0 < x+y := by omega
  unfold Margin at *
  apply Nat.le_of_mul_le_mul_left _ hxy
  calc
    _ ≤ (x+y) * (K^2 * C + (lo+x+L)^2 + 1) + x*y*(x+y) := Nat.le_add_right _ _
    _ = _ := chord (K^2 * C) L lo x y
    _ ≤ y * (K^2 * lo) + x * (K^2 * (lo+x+y)) :=
      Nat.add_le_add (Nat.mul_le_mul_left y left) (Nat.mul_le_mul_left x right)
    _ = (x+y) * (K^2 * (lo+x)) := by grind only

theorem below_margin {C K L n b : Nat} (m : Margin C K L n)
    (hb : K*b ≤ n+L) : C + b^2 < n := by
  unfold Margin at m
  apply Nat.lt_of_mul_lt_mul_left (a := K^2)
  calc
    _ = K^2 * C + (K*b)^2 := by grind only
    _ ≤ K^2 * C + (n+L)^2 :=
      Nat.add_le_add_left (Nat.pow_le_pow_left hb 2) _
    _ < K^2 * n := Nat.lt_of_succ_le m

/-- Nonnegative-integer form of the upper profile at threshold T.
The second branch says y ≤ U+1+(x-T)/I, with the denominator cleared. -/
def Bound (T U I x y : Nat) : Prop :=
  (x ≤ T → y ≤ U) ∧ (T < x → I*y + T ≤ I*(U+1) + x)

private theorem weaken {T U I x y : Nat} (h : Bound T U I x y) :
    I*y ≤ I*(U+1) + x := by
  rcases Nat.lt_or_ge T x with hx | hx
  · exact Nat.le_trans (Nat.le_add_right _ _) (h.2 hx)
  · have hy : y ≤ U+1 := Nat.le_succ_of_le (h.1 hx)
    exact Nat.le_trans (Nat.mul_le_mul_left I hy) (Nat.le_add_right _ _)

/-- Clearing both denominators and moving the threshold corrections to
the left avoids the negative intermediate term V + 1 - T. -/
private theorem compose {I O T C U V L a b n : Nat}
    (inner : I*b + T ≤ I*(U+1) + a)
    (outer : O*a + C ≤ O*(V+1) + n)
    (offset : I*O*(U+1) + O*(V+1) = L + O*T + C) :
    I*O*b ≤ n + L := by
  apply Nat.le_of_add_le_add_right (b := O*T+C)
  calc
    _ = O*(I*b + T) + C := by grind only
    _ ≤ O*(I*(U+1) + a) + C :=
      Nat.add_le_add_right (Nat.mul_le_mul_left O inner) C
    _ = I*O*(U+1) + (O*a + C) := by grind only
    _ ≤ I*O*(U+1) + (O*(V+1) + n) := Nat.add_le_add_left outer _
    _ = I*O*(U+1) + O*(V+1) + n := (Nat.add_assoc _ _ _).symm
    _ = n + L + (O*T+C) := by rw [offset]; grind only

def B : Nat := 10^37
def S : Nat := 15 * B
def D : Nat := 366242872985157909402876744417033315272
def A1 : Nat := 2261620896770683540397549
def A2 : Nat := 49320499281651297477828163730
def C : Nat := 1075561183956468383006052530970024
def U1 : Nat := 937869268697135
def U2 : Nat := 11359649350956027721
def V : Nat := 244671287553446487554921
def I1 : Nat := 1 + 53141^2
def I2 : Nat := 1 + 66110^2
def O : Nat := 1 + 66302^2
def K1 : Nat := I1 * O
def K2 : Nat := I2 * O
def L1 : Nat := K1*(U1+1) + O*(V+1)
def L2 : Nat := 1438413090230346992803731742123398346

theorem shifted_offset :
    I2*O*(U2+1) + O*(V+1) = L2 + O*A2 + C := by decide +kernel

/-- Either envelope may be used at the shared endpoint S. -/
def Envelope (n a b : Nat) : Prop :=
  (n ≤ S ∧ K1*b ≤ n + L1) ∨
  (S ≤ n ∧ ((a ≤ A2 ∧ b ≤ U2) ∨ (A2 < a ∧ K2*b ≤ n + L2)))

theorem envelope_of_bounds {n a b : Nat}
    (outer : O*a + C ≤ O*(V+1) + n)
    (first : Bound A1 U1 I1 a b) (second : Bound A2 U2 I2 a b) :
    Envelope n a b := by
  rcases Nat.le_total n S with h | h
  · have ho : O*a + 0 ≤ O*(V+1) + n := Nat.le_trans (Nat.le_add_right _ C) outer
    have hi : I1*b + 0 ≤ I1*(U1+1) + a := weaken first
    exact Or.inl ⟨h, compose hi ho (L := L1) (by decide +kernel)⟩
  · refine Or.inr ⟨h, ?_⟩
    rcases Nat.lt_or_ge A2 a with ha | ha
    · exact Or.inr ⟨ha, compose (second.2 ha) outer shifted_offset⟩
    · exact Or.inl ⟨ha, second.1 ha⟩

theorem margin_first {n : Nat} (hn : B ≤ n) (hs : n ≤ S) :
    Margin C K1 L1 n := by
  exact interpolate hn hs (by unfold Margin; decide +kernel) (by unfold Margin; decide +kernel)

theorem margin_second {n : Nat} (hs : S ≤ n) (hd : n ≤ D) :
    Margin C K2 L2 n := by
  exact interpolate hs hd (by unfold Margin; decide +kernel) (by unfold Margin; decide +kernel)

/-- Only the second real-valued affine majorant fails this test at D+1.
This is not failure of the recurrence, nor a claim about the rounded bound. -/
theorem at_D_succ :
    K2^2 * (D+1) < K2^2 * C + (D+1+L2)^2 := by decide +kernel

theorem safe_of_envelope {n a b : Nat} (hn : B ≤ n) (hd : n ≤ D)
    (e : Envelope n a b) : C + b^2 < n := by
  rcases e with ⟨hs, hb⟩ | ⟨hs, ⟨_, hb⟩ | ⟨_, hb⟩⟩
  · exact below_margin (margin_first hn hs) hb
  · have hu : C + U2^2 < S := by decide +kernel
    exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.pow_le_pow_left hb 2) C)
      (Nat.lt_of_lt_of_le hu hs)
  · exact below_margin (margin_second hs hd) hb

/-- Original transition guard, conditional only on the stated local bounds. -/
theorem safe {n a b : Nat} (hn : B ≤ n) (hd : n ≤ D)
    (outer : O*a + C ≤ O*(V+1) + n)
    (first : Bound A1 U1 I1 a b) (second : Bound A2 U2 I2 a b) : C + b^2 ≤ n :=
  Nat.le_of_lt (safe_of_envelope hn hd (envelope_of_bounds outer first second))

#print axioms safe
#print axioms at_D_succ
end MR002.Tail
