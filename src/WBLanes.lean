import WordBatchCore
namespace Mr002F37WordBatch
set_option autoImplicit false
variable {w x y c j k lo hi : Nat}

theorem lane_formula (w x j : Nat) :
    laneAt w x j = x / (2^w)^j % (2^w) := by
  change x / 2^(w*j) % 2^w = _
  rw [Nat.pow_mul]

theorem lane_lt (w x j : Nat) : laneAt w x j < 2^w := by
  rw [lane_formula]; exact Nat.mod_lt _ (Nat.two_pow_pos _)

@[simp] theorem lane_zero (w j : Nat) : laneAt w 0 j = 0 := by
  simp [lane_formula]

theorem lane_and (w x y j : Nat) :
    laneAt w (x &&& y) j = (laneAt w x j &&& laneAt w y j) := by
  change ((x &&& y) / 2^(w*j)) % 2^w =
    ((x / 2^(w*j)) % 2^w &&& (y / 2^(w*j)) % 2^w)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]

theorem lane_add (h : ∀ i, laneAt w x i + laneAt w y i < 2^w) (j : Nat) :
    laneAt w (x+y) j = laneAt w x j + laneAt w y j := by
  simp only [lane_formula] at h ⊢
  have hd (k : Nat) : (x+y)/(2^w)^k = x/(2^w)^k + y/(2^w)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih,
          Nat.add_div (Nat.two_pow_pos w), if_neg (Nat.not_le_of_lt (h k)),
          Nat.add_zero, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  rw [hd, Nat.add_mod, Nat.mod_eq_of_lt (h j)]

theorem lane_mul (h : ∀ i, c * laneAt w x i < 2^w) (j : Nat) :
    laneAt w (c*x) j = c * laneAt w x j := by
  simp only [lane_formula] at h ⊢
  have step (z : Nat) (hz : c * (z % 2^w) < 2^w) :
      c*z / 2^w = c*(z / 2^w) := by
    calc
      _ = c*(z % 2^w + 2^w * (z / 2^w)) / 2^w := by rw [Nat.mod_add_div]
      _ = _ := by
        rw [Nat.mul_add, Nat.mul_left_comm c (2^w), Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
            Nat.div_eq_of_lt hz, Nat.zero_add]
  have hd (k : Nat) : (c*x)/(2^w)^k = c*(x/(2^w)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih, step _ (h k), Nat.div_div_eq_div_mul]
  rw [hd, ← Nat.mul_mod_mod, Nat.mod_eq_of_lt (h j)]

theorem lane_mul_mask (hc : c < 2^w) (hm : ∀ i, laneAt w x i ≤ 1) (j : Nat) :
    laneAt w (c*x) j = c * laneAt w x j := by
  apply lane_mul
  intro i
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left c (hm i)) (by simpa using hc)

theorem lane_select (hm : ∀ i, laneAt w x i ≤ 1) (y j : Nat) :
    laneAt w (y &&& (x*(2^w-1))) j =
      if laneAt w x j = 1 then laneAt w y j else 0 := by
  have rp := Nat.two_pow_pos w
  rw [lane_and, Nat.mul_comm x, lane_mul_mask (c := 2^w-1) (by omega) hm]
  split
  · rename_i he
    rw [he, Nat.mul_one, Nat.and_two_pow_sub_one_of_lt_two_pow (lane_lt _ _ _)]
  · rename_i hn
    have hz : laneAt w x j = 0 := by have := hm j; omega
    rw [hz, Nat.mul_zero, Nat.and_zero]

theorem lane_cut (w x : Nat) (hj : j < k) :
    laneAt w (x % (2^w)^k) j = laneAt w x j := by
  simp only [lane_formula]
  have hf : (2^w)^k = (2^w)^j * (2^w)^(k-j) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hj)]
  have hd : 2^w ∣ (2^w)^(k-j) := by
    simpa using Nat.pow_dvd_pow (2^w) (show 1 ≤ k-j by omega)
  rw [hf, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd]

theorem lane_lo (hx : x < (2^w)^k) (hj : j < k) (y : Nat) :
    laneAt w (x + (2^w)^k * y) j = laneAt w x j := by
  rw [← lane_cut w (x + (2^w)^k*y) hj, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem lane_hi (hx : x < (2^w)^k) (hj : k ≤ j) (y : Nat) :
    laneAt w (x + (2^w)^k*y) j = laneAt w y (j-k) := by
  simp only [lane_formula]
  have hf : (2^w)^j = (2^w)^k * (2^w)^(j-k) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le hj]
  rw [hf, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.pow_pos (Nat.two_pow_pos w)),
      Nat.div_eq_of_lt hx, Nat.zero_add]

theorem lane_up (w x : Nat) (hj : k ≤ j) :
    laneAt w ((2^w)^k*x) j = laneAt w x (j-k) := by
  simpa using lane_hi (w := w) (x := 0) (Nat.pow_pos (Nat.two_pow_pos w)) hj x

theorem lane_down (w x k j : Nat) :
    laneAt w (x / (2^w)^k) j = laneAt w x (k+j) := by
  simp only [lane_formula, Nat.div_div_eq_div_mul, Nat.pow_add]

theorem lane_ge_iff_mod (hz : x % (2^w)^k = 0) (ha : laneAt w x j = 1) : k ≤ j := by
  by_cases h : j < k
  · rw [← lane_cut w x h, hz, lane_zero] at ha; contradiction
  · omega

theorem lane_lt_of_bound (hx : x < (2^w)^k) (ha : laneAt w x j = 1) : j < k := by
  by_cases h : k ≤ j
  · have hb := Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (Nat.two_pow_pos w) h)
    rw [lane_formula, Nat.div_eq_of_lt hb, Nat.zero_mod] at ha; contradiction
  · omega

def wbOnes (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => 1 + r * wbOnes r k

theorem wbOnes_eq {r : Nat} (hr : 1 < r) (n : Nat) :
    (r^n - 1) / (r-1) = wbOnes r n := by
  have he : 1 + (r-1) * wbOnes r n = r^n := by
    induction n with
    | zero => simp [wbOnes]
    | succ n ih =>
      rw [wbOnes, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc,
          Nat.add_sub_of_le (show 1 ≤ r by omega), Nat.mul_left_comm (r-1) r,
          Nat.pow_succ', ← ih, Nat.mul_add, Nat.mul_one]
  rw [← he, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (show 0 < r-1 by omega)]

theorem lane_ones (hw : 0 < w) (n j : Nat) :
    laneAt w (wbOnes (2^w) n) j = if j < n then 1 else 0 := by
  have hr : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
  induction n generalizing j with
  | zero => simp [wbOnes]
  | succ n ih =>
    cases j with
    | zero => simp [wbOnes, lane_formula, Nat.mod_eq_of_lt hr]
    | succ j =>
      rw [wbOnes, lane_formula, Nat.pow_succ', ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.div_eq_of_lt hr, Nat.zero_add]
      simpa [lane_formula] using ih j

theorem lane_unit (hw : 0 < w) (lo hi j : Nat) :
    laneAt w (unitMaskRange w lo hi) j = if lo ≤ j ∧ j < hi then 1 else 0 := by
  unfold unitMaskRange
  simp only [Nat.blt_eq]
  split
  · rename_i h
    change laneAt w (((2^(w*(hi-lo))-1)/(2^w-1))*2^(w*lo)) j = _
    have hr : 1 < 2^w := Nat.one_lt_pow (by omega) (by decide)
    rw [Nat.pow_mul, Nat.pow_mul, wbOnes_eq hr, Nat.mul_comm _ ((2^w)^lo)]
    by_cases hj : lo ≤ j
    · rw [lane_up w _ hj, lane_ones hw]
      simp [hj, show j-lo < hi-lo ↔ j < hi by omega]
    · have hlt : j < lo := by omega
      rw [← lane_cut w _ hlt, Nat.mul_mod_right, lane_zero, if_neg (by omega)]
  · rw [lane_zero, if_neg (by omega)]

theorem lane_shape (hw : 0 < w) (hs : (x &&& unitMaskRange w lo hi) = x) (j : Nat) :
    laneAt w x j ≤ 1 := by
  have he := congrArg (fun z => laneAt w z j) hs
  change laneAt w (x &&& unitMaskRange w lo hi) j = laneAt w x j at he
  rw [lane_and, lane_unit hw] at he
  have hb := Nat.and_le_right (n := laneAt w x j) (m := if lo ≤ j ∧ j < hi then 1 else 0)
  rw [he] at hb
  split at hb <;> omega

theorem lane_half (hw : 0 < w) (hj : j < k)
    (hs : (x &&& (2^(w-1) * unitMaskRange w 0 k)) = 0) : laneAt w x j < 2^(w-1) := by
  have hm (i : Nat) : laneAt w (unitMaskRange w 0 k) i ≤ 1 := by
    rw [lane_unit hw]; split <;> omega
  have hh : (2:Nat)^(w-1) < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  have he := congrArg (fun z => laneAt w z j) hs
  change laneAt w (x &&& (2^(w-1)*unitMaskRange w 0 k)) j = laneAt w 0 j at he
  rw [lane_and, lane_mul_mask hh hm, lane_unit hw, if_pos ⟨Nat.zero_le j, hj⟩,
      Nat.mul_one, lane_zero] at he
  by_cases h : 2^(w-1) ≤ laneAt w x j
  · have hu : laneAt w x j < 2^(w-1+1) := by
      rw [Nat.sub_add_cancel hw]; exact lane_lt _ _ _
    have ht := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h hu
    have hf := congrArg (fun z : Nat => z.testBit (w-1)) he
    simp [Nat.testBit_and, ht, Nat.testBit_two_pow_self] at hf
  · omega
#print axioms lane_half
#print axioms lane_select
end Mr002F37WordBatch