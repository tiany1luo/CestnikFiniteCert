import WBLanes
import WBExtract
namespace Mr002F37WordBatch
open Mr002F37SeedPilot Mr002FormalF1.FiniteChecker
set_option autoImplicit false
variable {w x y j k lo hi : Nat}

theorem lane_slice (w x n : Nat) (hl : lo ≤ j) (hu : j < hi) :
    laneAt w (sliceRange w n x lo hi) j = laneAt w x j := by
  unfold sliceRange
  simp only [Nat.blt_eq, if_pos (Nat.lt_of_le_of_lt hl hu)]
  split
  · rfl
  · change laneAt w (((x / 2^(w*lo)) % 2^(w*(hi-lo))) * 2^(w*lo)) j = _
    simp only [Nat.pow_mul]
    rw [Nat.mul_comm _ ((2^w)^lo), lane_up w _ hl,
      lane_cut w _ (show j-lo < hi-lo by omega), lane_down, Nat.add_sub_of_le hl]

theorem lane_next {n e : Nat} (h : x < (2^w)^n) (he : e < 2^w) (hj : j < n) :
    laneAt w ((x / 2^w) + e * (2^w)^(n-1)) j =
      if j+1 < n then laneAt w x (j+1) else e := by
  have hh : (2^w)^n = 2^w * (2^w)^(n-1) := by
    rw [← Nat.pow_succ', show (n-1).succ = n by omega]
  have hp : x / 2^w + e * (2^w)^(n-1) = (x+(2^w)^n*e)/2^w := by
    rw [hh, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w), Nat.mul_comm e]
  have hd := lane_down w (x+(2^w)^n*e) 1 j
  rw [Nat.pow_one, Nat.add_comm 1] at hd
  rw [hp, hd]
  split
  · rename_i hlt; exact lane_lo h hlt e
  · rw [lane_hi h (show n ≤ j+1 by omega), show j+1-n = 0 by omega]
    simp [lane_formula, Nat.mod_eq_of_lt he]

theorem lane_pWin {p n d : Nat} (w x : Nat) (hj : j < n) (hd : d ≤ p+j) :
    laneAt w (if d ≤ p then (x/(2^w)^(p-d)) % (2^w)^n
        else ((x % (2^w)^n)*(2^w)^(d-p)) % (2^w)^n) j =
      laneAt w x (p+j-d) := by
  split
  · rw [lane_cut w _ hj, lane_down, show p-d+j = p+j-d by omega]
  · rw [lane_cut w _ hj, Nat.mul_comm _ ((2^w)^(d-p)), lane_up w _ (show d-p ≤ j by omega),
      lane_cut w _ (show j-(d-p) < n by omega), show j-(d-p) = p+j-d by omega]

theorem lane_ext {p n e : Nat} (hx : x < (2^w)^p) (hy : y < (2^w)^n) (hj : j < p+n) :
    laneAt w (x + (2^w)^p * (y + (2^w)^n * e)) j =
      if j < p then laneAt w x j else laneAt w y (j-p) := by
  split
  · rename_i hl; exact lane_lo hx hl _
  · rw [lane_hi hx (show p ≤ j by omega), lane_lo hy (show j-p < n by omega)]

theorem lane_active {lo hi w x j : Nat} (hw : 0 < w)
    (hs : (x &&& unitMaskRange w lo hi) = x) (ha : laneAt w x j = 1) :
    lo ≤ j ∧ j < hi := by
  have he := congrArg (fun z => laneAt w z j) hs
  rw [lane_and, lane_unit hw, ha] at he
  split at he
  · assumption
  · simp at he

theorem packedBits_lane (w data : Nat) :
    ∀ h j : Nat, j < 2^h → (packedBits w data h).get j h = laneAt w data j
  | 0, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst j
    simp [packedBits,NTree.get,lane_formula,Nat.shiftLeft_eq]
  | h+1, j, hj => by
    have eqsh : 1 <<< h = 2^h := by simp [Nat.shiftLeft_eq]
    by_cases lt : j < 2^h
    · rw [packedBits, get_node_left _ _ h j (by simpa [eqsh] using lt)]
      exact packedBits_lane w data h j lt
    · have ge : 2^h ≤ j := by omega
      have jl : j - 2^h < 2^h := by rw [Nat.pow_succ] at hj; omega
      rw [packedBits, get_node_right _ _ h j (by simpa [eqsh] using ge),eqsh]
      rw [packedBits_lane w _ h _ jl]
      change laneAt w (data >>> (w*(2^h))) (j-2^h) = _
      rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,lane_down]
      congr 1
      omega

theorem checkTreeWordEq_sound (w : Nat) :
    ∀ (h : Nat) (t : NTree) (data : Nat),
      checkTreeWordEq w h t data = true →
      ∀ j < 2^h, t.get j h = laneAt w data j
  | 0, .leaf v, data, chk, j, hj => by
    have : j = 0 := by simp at hj; omega
    subst j
    simp [checkTreeWordEq] at chk
    simpa [NTree.get,lane_formula] using chk
  | 0, .empty, _, chk, _, _ => by simp [checkTreeWordEq] at chk
  | 0, .node _ _, _, chk, _, _ => by simp [checkTreeWordEq] at chk
  | h+1, .empty, _, chk, _, _ => by simp [checkTreeWordEq] at chk
  | h+1, .leaf _, _, chk, _, _ => by simp [checkTreeWordEq] at chk
  | h+1, .node l r, data, chk, j, hj => by
    simp only [checkTreeWordEq, Bool.and_eq_true] at chk
    have eqsh : 1 <<< h = 2^h := by simp [Nat.shiftLeft_eq]
    by_cases lt : j < 2^h
    · rw [get_node_left _ _ h j (by simpa [eqsh] using lt)]
      rw [checkTreeWordEq_sound w h l _ chk.1 j lt]
      change laneAt w (data % 2^(w*(2^h))) j = _
      rw [Nat.pow_mul,lane_cut w data lt]
    · have ge : 2^h ≤ j := by omega
      have jr : j - 2^h < 2^h := by rw [Nat.pow_succ] at hj; omega
      rw [get_node_right _ _ h j (by simpa [eqsh] using ge),eqsh]
      rw [checkTreeWordEq_sound w h r _ chk.2 _ jr]
      change laneAt w (data / 2^(w*(2^h))) (j-2^h) = _
      rw [Nat.pow_mul,lane_down]
      congr 1
      omega

#print axioms checkTreeWordEq_sound
#print axioms packedBits_lane
end Mr002F37WordBatch