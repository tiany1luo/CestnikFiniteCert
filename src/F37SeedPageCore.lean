import FiniteChecker
import ShardReplay

/-!
  MR002-F37-SEED-PILOT: Local paged packed seed + fused step/visit scanner core.
  Codex integration: kernel proof and namespace repairs, retaining the scanner specification.
  Status: prepared statically by Hydrogen; pending kernel compilation by Dot.
-/
namespace Mr002F37SeedPilot
open Mr002FormalF1.Core
open Mr002FormalF1.FiniteChecker
open Mr002FormalF1.ShardReplay
set_option autoImplicit false

/-! ### 1. Basic Utilities & Packed Binary Tree Builder -/

def isOkUnit : Except CheckError Unit → Bool
  | .ok () => true
  | .error _ => false

theorem ok_of_isOkUnit {c : Except CheckError Unit} (h : isOkUnit c = true) : c = .ok () := by
  cases c with
  | error _ => cases h
  | ok u => cases u; rfl

/-- Parameterized packed `NTree` builder (`w` bits per leaf entry). -/
def packedBits (w data : Nat) : Nat → NTree
  | 0 => .leaf (data % (1 <<< w))
  | h + 1 => .node (packedBits w data h) (packedBits w (data >>> (w * (1 <<< h))) h)

def zeroTree : Nat → NTree
  | 0 => .leaf 0
  | h + 1 => .node (zeroTree h) (zeroTree h)

/-! ### 2. Bounded Power-of-Two `1 <<< k` Facts (`k < 32`) -/

private def shlDoubleCheck : Nat → Bool
  | 0 => true
  | k + 1 => ((1 <<< (k + 1)) == (1 <<< k) + (1 <<< k)) && shlDoubleCheck k

private theorem shlDoubleCheck_ok : shlDoubleCheck 32 = true := by decide

private theorem shlDouble_of_le (n : Nat) (h : shlDoubleCheck n = true) :
    ∀ k < n, 1 <<< (k + 1) = (1 <<< k) + (1 <<< k) := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [shlDoubleCheck, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

theorem shl_succ_lt32 {k : Nat} (hk : k < 32) :
    1 <<< (k + 1) = (1 <<< k) + (1 <<< k) :=
  shlDouble_of_le 32 shlDoubleCheck_ok k hk

theorem shl_add_lt32 : ∀ (a b : Nat), a + b < 32 →
    1 <<< (a + b) = (1 <<< b) * (1 <<< a)
  | a, 0, _ => by
    have h0 : 1 <<< 0 = 1 := rfl
    rw [h0, Nat.one_mul, Nat.add_zero]
  | a, b + 1, hab => by
    have ih := shl_add_lt32 a b (by omega)
    rw [← Nat.add_assoc, shl_succ_lt32 (by omega), ih, shl_succ_lt32 (by omega), Nat.add_mul]

/-! ### 3. `O(1)` Structural Subtree Projection & 2-Block Meta Window -/

theorem get_empty : ∀ (h i : Nat), NTree.empty.get i h = 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem get_leaf_succ (v h i : Nat) : (NTree.leaf v).get i (h + 1) = 0 := rfl

theorem get_node_left (l r : NTree) (h i : Nat) (hi : i < 1 <<< h) :
    (NTree.node l r).get i (h + 1) = l.get i h := by
  rw [NTree.get]
  simp only [hi, ↓reduceIte]

theorem get_node_right (l r : NTree) (h i : Nat) (hlo : 1 <<< h ≤ i) :
    (NTree.node l r).get i (h + 1) = r.get (i - (1 <<< h)) h := by
  rw [NTree.get]
  have hnot : ¬ (i < 1 <<< h) := Nat.not_lt.mpr hlo
  simp only [hnot, ↓reduceIte]

/-- Extract the height-`leafH` subtree at block index `blk` from a height-`leafH + k` tree. -/
def subtreeAt : NTree → Nat → Nat → NTree
  | t, 0, _ => t
  | .node l r, k + 1, blk =>
    let half := 1 <<< k
    if blk < half then subtreeAt l k blk else subtreeAt r k (blk - half)
  | _, _ + 1, _ => .empty

theorem get_subtreeAt :
    ∀ (k leafH blk off : Nat) (t : NTree),
      leafH + k < 32 →
      blk < 1 <<< k →
      off < 1 <<< leafH →
      t.get (blk * (1 <<< leafH) + off) (leafH + k) =
        (subtreeAt t k blk).get off leafH
  | 0, leafH, blk, off, t, _, hblk, _ => by
    have h1 : 1 <<< 0 = 1 := rfl
    rw [h1] at hblk
    have hb : blk = 0 := by omega
    subst hb
    simp [subtreeAt]
  | k + 1, leafH, blk, off, .empty, h32, hblk, hoff => by
    change NTree.empty.get _ _ = NTree.empty.get _ _
    rw [get_empty, get_empty]
  | k + 1, leafH, blk, off, .leaf v, h32, hblk, hoff => by
    change 0 = NTree.empty.get off leafH
    rw [get_empty]
  | k + 1, leafH, blk, off, .node l r, h32, hblk, hoff => by
    have hsplit : 1 <<< (leafH + k) = (1 <<< k) * (1 <<< leafH) := shl_add_lt32 leafH k (by omega)
    by_cases hb : blk < 1 <<< k
    · have hmul : (blk + 1) * (1 <<< leafH) ≤ (1 <<< k) * (1 <<< leafH) :=
        Nat.mul_le_mul_right (1 <<< leafH) hb
      rw [Nat.add_mul, Nat.one_mul] at hmul
      have hlt : blk * (1 <<< leafH) + off < 1 <<< (leafH + k) := by omega
      rw [← Nat.add_assoc, get_node_left l r (leafH + k) _ hlt]
      simp only [subtreeAt, hb, ↓reduceIte]
      exact get_subtreeAt k leafH blk off l (by omega) hb hoff
    · have hge : 1 <<< k ≤ blk := Nat.le_of_not_lt hb
      have hmul : (1 <<< k) * (1 <<< leafH) ≤ blk * (1 <<< leafH) :=
        Nat.mul_le_mul_right (1 <<< leafH) hge
      have hgeIdx : 1 <<< (leafH + k) ≤ blk * (1 <<< leafH) + off := by omega
      rw [← Nat.add_assoc, get_node_right l r (leafH + k) _ hgeIdx]
      have hsubMul : ((blk - (1 <<< k)) + (1 <<< k)) * (1 <<< leafH) =
          (blk - (1 <<< k)) * (1 <<< leafH) + (1 <<< k) * (1 <<< leafH) :=
        Nat.add_mul _ _ _
      rw [Nat.sub_add_cancel hge] at hsubMul
      have hsubIdx : blk * (1 <<< leafH) + off - 1 <<< (leafH + k) =
          (blk - (1 <<< k)) * (1 <<< leafH) + off := by omega
      rw [hsubIdx]
      simp only [subtreeAt, hb, ↓reduceIte]
      have hrem : blk < (1 <<< k) + (1 <<< k) := by
        have hs := shl_succ_lt32 (k := k) (by omega)
        omega
      exact get_subtreeAt k leafH (blk - (1 <<< k)) off r (by omega) (by omega) hoff

/-- Two adjacent `32`-entry (`height 5`) subtrees covering any value span `≤ 33` starting in `[32*blk, 32*blk+32)`. -/
def windowTree6 (t : NTree) (tExp blk : Nat) : NTree :=
  NTree.node (subtreeAt t (tExp - 5) blk) (subtreeAt t (tExp - 5) (blk + 1))

theorem get_windowTree6 {t : NTree} {tExp blk v : Nat}
    (ht : 5 ≤ tExp) (h32 : tExp < 32)
    (hb1 : blk + 1 < 1 <<< (tExp - 5))
    (hv1 : blk * 32 ≤ v) (hv2 : v < blk * 32 + 64) :
    (windowTree6 t tExp blk).get (v - blk * 32) 6 = t.get v tExp := by
  have heqExp : 5 + (tExp - 5) = tExp := by omega
  have h5 : 1 <<< 5 = 32 := rfl
  have hMulSucc : (blk + 1) * 32 = blk * 32 + 32 := by rw [Nat.add_mul, Nat.one_mul]
  unfold windowTree6
  by_cases hleft : v - blk * 32 < 32
  · have hlt : v - blk * 32 < 1 <<< 5 := by simpa [h5] using hleft
    rw [get_node_left _ _ 5 (v - blk * 32) hlt]
    have hgt := get_subtreeAt (tExp - 5) 5 blk (v - blk * 32) t (by omega) (by omega) hlt
    rw [heqExp, h5, show blk * 32 + (v - blk * 32) = v by omega] at hgt
    exact hgt.symm
  · have hge : 1 <<< 5 ≤ v - blk * 32 := by rw [h5]; omega
    rw [get_node_right _ _ 5 (v - blk * 32) hge, h5]
    have hoff : v - blk * 32 - 32 = v - (blk + 1) * 32 := by omega
    have hlt2 : v - (blk + 1) * 32 < 1 <<< 5 := by rw [h5]; omega
    rw [hoff]
    have hgt := get_subtreeAt (tExp - 5) 5 (blk + 1) (v - (blk + 1) * 32) t (by omega) hb1 hlt2
    rw [heqExp, h5, show (blk + 1) * 32 + (v - (blk + 1) * 32) = v by omega] at hgt
    exact hgt.symm

/-! ### 4. Linear `List` Indexing & Linear Tree Flattening (`toListAux`) -/

def listAt : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => listAt xs i

theorem listAt_append (xs ys : List Nat) (i : Nat) :
    listAt (xs ++ ys) i = if i < xs.length then listAt xs i else listAt ys (i - xs.length) := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [listAt]
    | succ i =>
      simp [listAt, ih, Nat.succ_lt_succ_iff]






theorem listAt_eq_listGetElem : ∀ (xs : List Nat) (i : Nat) (hi : i < xs.length),
    listAt xs i = xs[i]
  | [], i, hi => by simp at hi
  | x :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => by
    simp only [listAt]
    exact listAt_eq_listGetElem xs i (by simp only [List.length_cons] at hi; omega)

def listZipAll (p : Nat → Nat → Bool) : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => p x y && listZipAll p xs ys

theorem listZipAll_sound {p : Nat → Nat → Bool} :
    ∀ (xs ys : List Nat), listZipAll p xs ys = true →
      ∀ i, i < xs.length → i < ys.length ∧ p (listAt xs i) (listAt ys i) = true
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], h, _, _ => by simp [listZipAll] at h
  | x :: xs, y :: ys, h, 0, _ => by
    simp only [listZipAll, Bool.and_eq_true] at h
    simp only [listAt, List.length_cons]
    exact ⟨by omega, h.1⟩
  | x :: xs, y :: ys, h, i + 1, hi => by
    simp only [listZipAll, Bool.and_eq_true] at h
    have ih := listZipAll_sound xs ys h.2 i (by simp only [List.length_cons] at hi; omega)
    simp only [listAt, List.length_cons]
    exact ⟨by omega, ih.2⟩

def appendZeros : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => 0 :: appendZeros n acc

theorem appendZeros_length (n : Nat) (acc : List Nat) :
    (appendZeros n acc).length = n + acc.length := by
  induction n with
  | zero => simp [appendZeros]
  | succ n ih => simp [appendZeros, ih]; omega

theorem appendZeros_append (n : Nat) (acc : List Nat) :
    appendZeros n acc = appendZeros n [] ++ acc := by
  induction n with
  | zero => simp [appendZeros]
  | succ n ih => simp [appendZeros, ih]

theorem listAt_appendZeros (n : Nat) (acc : List Nat) (i : Nat) (hi : i < n) :
    listAt (appendZeros n acc) i = 0 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [appendZeros, listAt]
    | succ i =>
      simp only [appendZeros, listAt]
      exact ih i (by omega)

end Mr002F37SeedPilot
namespace Mr002FormalF1.FiniteChecker.NTree

def toListAux : NTree → Nat → List Nat → List Nat
  | t, 0, acc => (match t with | .leaf v => v | _ => 0) :: acc
  | .node l r, h + 1, acc => toListAux l h (toListAux r h acc)
  | _, h + 1, acc => Mr002F37SeedPilot.appendZeros (1 <<< (h + 1)) acc

end Mr002FormalF1.FiniteChecker.NTree
namespace Mr002F37SeedPilot
open Mr002FormalF1.Core Mr002FormalF1.FiniteChecker Mr002FormalF1.ShardReplay
set_option autoImplicit false

theorem toListAux_length : ∀ (t : NTree) (h : Nat) (acc : List Nat),
    h < 32 → (t.toListAux h acc).length = (1 <<< h) + acc.length
  | t, 0, acc, _ => by
    have h0 : 1 <<< 0 = 1 := rfl
    rw [h0]
    cases t <;> simp only [NTree.toListAux, List.length_cons] <;> omega

  | .node l r, h + 1, acc, hh => by
    simp only [NTree.toListAux]
    rw [toListAux_length l h _ (by omega), toListAux_length r h acc (by omega), shl_succ_lt32 (by omega)]
    omega
  | .empty, h + 1, acc, _ => by
    simp only [NTree.toListAux, appendZeros_length]
  | .leaf v, h + 1, acc, _ => by
    simp only [NTree.toListAux, appendZeros_length]

theorem toListAux_append : ∀ (t : NTree) (h : Nat) (acc : List Nat),
    t.toListAux h acc = t.toListAux h [] ++ acc
  | t, 0, acc => by cases t <;> rfl
  | .node l r, h + 1, acc => by
    simp only [NTree.toListAux]
    rw [toListAux_append l h (r.toListAux h acc), toListAux_append r h acc,
        toListAux_append l h (r.toListAux h []), List.append_assoc]
  | .empty, h + 1, acc => appendZeros_append (1 <<< (h + 1)) acc
  | .leaf _, h + 1, acc => appendZeros_append (1 <<< (h + 1)) acc

theorem listAt_toListAux : ∀ (t : NTree) (h : Nat) (acc : List Nat) (i : Nat),
    h < 32 → i < 1 <<< h →
    listAt (t.toListAux h acc) i = t.get i h
  | t, 0, acc, i, _, hi => by
    have h0 : 1 <<< 0 = 1 := rfl
    rw [h0] at hi
    have hi0 : i = 0 := by omega
    subst hi0
    cases t <;> rfl
  | .empty, h + 1, acc, i, _, hi => by
    change listAt (appendZeros (1 <<< (h+1)) acc) i = 0
    exact listAt_appendZeros _ acc i hi
  | .leaf v, h + 1, acc, i, _, hi => by
    change listAt (appendZeros (1 <<< (h+1)) acc) i = 0
    exact listAt_appendZeros _ acc i hi
  | .node l r, h + 1, acc, i, hh, hi => by
    rw [NTree.toListAux, toListAux_append l h (r.toListAux h acc), listAt_append]
    have hlen : (l.toListAux h []).length = 1 <<< h := by
      simpa using toListAux_length l h [] (by omega)
    rw [hlen]
    by_cases hlt : i < 1 <<< h
    · rw [ite_eq_left hlt, get_node_left l r h i hlt]
      exact listAt_toListAux l h [] i (by omega) hlt
    · have hge : 1 <<< h ≤ i := Nat.le_of_not_lt hlt
      have hs : 1 <<< (h + 1) = (1 <<< h) + (1 <<< h) := shl_succ_lt32 (by omega)
      rw [ite_eq_right hlt, get_node_right l r h i hge]
      exact listAt_toListAux r h acc (i - (1 <<< h)) (by omega) (by omega)

/-! ### 5. Fast `O(N)` Array/Tree Equality & Dominance Bridges (Zero `Array[v]!` Scan) -/

theorem array_eq_tree_of_zipEq {arr : Array Nat} {t : NTree} {h : Nat}
    (hh : h < 32) (hle : arr.size ≤ 1 <<< h)
    (hzip : listZipAll (· == ·) arr.toList (t.toListAux h []) = true) :
    ∀ v < arr.size, arr[v]! = t.get v h := by
  intro v hv
  have hvList : v < arr.toList.length := by simpa using hv
  obtain ⟨_, hpred⟩ := listZipAll_sound arr.toList (t.toListAux h []) hzip v hvList
  have heq : listAt arr.toList v = listAt (t.toListAux h []) v := beq_iff_eq.mp hpred
  rw [listAt_toListAux t h [] v hh (by omega), listAt_eq_listGetElem arr.toList v hvList] at heq
  simpa [hv] using heq

theorem array_eq_array_of_zipEq {arr1 arr2 : Array Nat}
    (hzip : listZipAll (· == ·) arr1.toList arr2.toList = true) :
    ∀ v < arr1.size, v < arr2.size ∧ arr2[v]! = arr1[v]! := by
  intro v hv1
  have hv1L : v < arr1.toList.length := by simpa using hv1
  obtain ⟨hv2L, hpred⟩ := listZipAll_sound arr1.toList arr2.toList hzip v hv1L
  have hv2 : v < arr2.size := by simpa using hv2L
  have heq : listAt arr1.toList v = listAt arr2.toList v := beq_iff_eq.mp hpred
  rw [listAt_eq_listGetElem arr1.toList v hv1L, listAt_eq_listGetElem arr2.toList v hv2L] at heq
  refine ⟨hv2, ?_⟩
  have heq' : arr2.toList[v] = arr1.toList[v] := heq.symm
  simpa [hv1, hv2] using heq'

theorem array_le_array_of_zipLe {arr1 arr2 : Array Nat}
    (hzip : listZipAll Nat.ble arr1.toList arr2.toList = true) :
    ∀ v < arr1.size, arr1[v]! ≤ arr2[v]! := by
  intro v hv1
  have hv1L : v < arr1.toList.length := by simpa using hv1
  obtain ⟨hv2L, hpred⟩ := listZipAll_sound arr1.toList arr2.toList hzip v hv1L
  have hv2 : v < arr2.size := by simpa using hv2L
  have hle : listAt arr1.toList v ≤ listAt arr2.toList v := Nat.ble_eq.mp hpred
  rw [listAt_eq_listGetElem arr1.toList v hv1L, listAt_eq_listGetElem arr2.toList v hv2L] at hle
  simpa [hv1, hv2] using hle

/-! ### 6. Fused Local Page Step + Visit Scanner & Soundness -/

def checkOffsetRange
    (low2 f2 l2 prevTree curTree : NTree)
    (prevExp curExp : Nat)
    (prevBase curBase metaBase numVisits : Nat)
    (stepLoOff stepHiOff visitLoOff visitHiOff : Nat) :
    Nat → List Nat → Bool
  | _, [] => true
  | _, [_] => true
  | idx, cur :: next :: rest =>
    let n := curBase + idx
    let needStep := Nat.ble stepLoOff idx && Nat.blt idx stepHiOff
    let needVisit := Nat.ble visitLoOff idx && Nat.blt idx visitHiOff
    let mOff := cur - metaBase
    let b := low2.get mOff 6
    let d := b * b
    let p := n - d
    let pVal :=
      if p < curBase then prevTree.get (p - prevBase) prevExp
      else curTree.get (p - curBase) curExp
    let stepOk : Bool :=
      if needStep then
        Nat.ble metaBase cur && Nat.blt mOff 64 && Nat.blt cur numVisits &&
        Nat.ble cur n && Nat.ble d n && Nat.ble prevBase p && (next == pVal + 1)
      else true
    let fv := f2.get mOff 6
    let lv := l2.get mOff 6
    let visitOk : Bool :=
      if needVisit then
        Nat.ble metaBase cur && Nat.blt mOff 64 && Nat.blt cur numVisits &&
        Nat.ble fv n && Nat.ble n lv
      else true
    stepOk && visitOk &&
      checkOffsetRange low2 f2 l2 prevTree curTree prevExp curExp
        prevBase curBase metaBase numVisits stepLoOff stepHiOff visitLoOff visitHiOff
        (idx + 1) (next :: rest)
termination_by _ xs => xs.length

def fusedPageScan
    (lowTree fTree lTree prevTree curTree : NTree)
    (lowExp visitExp prevExp curExp : Nat)
    (prevBase curBase edgeNext vBlk numVisits : Nat)
    (stepLoOff stepHiOff visitLoOff visitHiOff : Nat) : Bool :=
  let low2 := windowTree6 lowTree lowExp vBlk
  let f2 := windowTree6 fTree visitExp vBlk
  let l2 := windowTree6 lTree visitExp vBlk
  let xs := curTree.toListAux curExp [edgeNext]
  checkOffsetRange low2 f2 l2 prevTree curTree prevExp curExp
    prevBase curBase (vBlk * 32) numVisits stepLoOff stepHiOff visitLoOff visitHiOff
    0 xs

private theorem checkOffsetRange_sound
    (a : Nat → Nat) (fstA lastA : Array Nat)
    (low2 f2 l2 prevTree curTree : NTree)
    (prevExp curExp prevBase curBase metaBase numVisits : Nat)
    (stepLoOff stepHiOff visitLoOff visitHiOff : Nat)
    (hNumV : numVisits = fstA.size)
    (hFstSz : fstA.size = lastA.size)
    (hPrevAdd : prevBase + (1 <<< prevExp) = curBase)
    (hPrevEq : ∀ j < 1 <<< prevExp, a (prevBase + j) = prevTree.get j prevExp)
    (hCurEq : ∀ j < 1 <<< curExp, a (curBase + j) = curTree.get j curExp)
    (hLowMeta : ∀ v, metaBase ≤ v → v - metaBase < 64 → v < numVisits →
      a v = low2.get (v - metaBase) 6)
    (hFstMeta : ∀ v, metaBase ≤ v → v - metaBase < 64 → v < numVisits →
      fstA[v]! = f2.get (v - metaBase) 6)
    (hLstMeta : ∀ v, metaBase ≤ v → v - metaBase < 64 → v < numVisits →
      lastA[v]! = l2.get (v - metaBase) 6) :
    ∀ (idx : Nat) (xs : List Nat),
      idx + (xs.length - 1) ≤ 1 <<< curExp →
      (∀ k, k < xs.length → listAt xs k = a (curBase + idx + k)) →
      checkOffsetRange low2 f2 l2 prevTree curTree prevExp curExp
        prevBase curBase metaBase numVisits stepLoOff stepHiOff visitLoOff visitHiOff
        idx xs = true →
      (∀ j, idx ≤ j → j < idx + (xs.length - 1) →
        stepLoOff ≤ j → j < stepHiOff → Step a (curBase + j)) ∧
      (∀ j, idx ≤ j → j < idx + (xs.length - 1) →
        visitLoOff ≤ j → j < visitHiOff →
        a (curBase + j) < fstA.size ∧ fstA[a (curBase + j)]! ≤ curBase + j ∧ curBase + j ≤ lastA[a (curBase + j)]!)
  | _, [], _, _, _ => ⟨fun _ h1 h2 => by simp at h2; omega, fun _ h1 h2 => by simp at h2; omega⟩
  | _, [_], _, _, _ => ⟨fun _ h1 h2 => by simp at h2; omega, fun _ h1 h2 => by simp at h2; omega⟩
  | idx, cur :: next :: rest, hBound, hList, hScan => by
    unfold checkOffsetRange at hScan
    dsimp only at hScan
    simp only [Bool.and_eq_true] at hScan
    rcases hScan with ⟨⟨hStepB, hVisitB⟩, hRestB⟩
    have hCur : cur = a (curBase + idx) := by
      have h0 := hList 0 (by simp)
      simpa [listAt] using h0
    have hNext : next = a (curBase + idx + 1) := by
      have h1 := hList 1 (by simp)
      simpa [listAt, Nat.add_assoc] using h1
    have hListNext : ∀ k, k < (next :: rest).length →
        listAt (next :: rest) k = a (curBase + (idx + 1) + k) := by
      intro k hk
      have hk' : k + 1 < (cur :: next :: rest).length := by simp only [List.length_cons] at hk ⊢; omega
      have hx := hList (k + 1) hk'
      simpa [listAt, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hx
    have hBoundNext : (idx + 1) + ((next :: rest).length - 1) ≤ 1 <<< curExp := by
      simp only [List.length_cons] at hBound ⊢
      omega
    obtain ⟨ihStep, ihVisit⟩ :=
      checkOffsetRange_sound a fstA lastA low2 f2 l2 prevTree curTree
        prevExp curExp prevBase curBase metaBase numVisits stepLoOff stepHiOff visitLoOff visitHiOff
        hNumV hFstSz hPrevAdd hPrevEq hCurEq hLowMeta hFstMeta hLstMeta
        (idx + 1) (next :: rest) hBoundNext hListNext hRestB
    refine ⟨?_, ?_⟩
    · intro j hj1 hj2 hs1 hs2
      by_cases hjeq : j = idx
      · subst j
        have hNeed : (Nat.ble stepLoOff idx && Nat.blt idx stepHiOff) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
          exact ⟨hs1, hs2⟩
        rw [Bool.and_eq_true] at hNeed
        rw [ite_eq_left hNeed] at hStepB
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq] at hStepB
        rcases hStepB with ⟨⟨⟨⟨⟨⟨hMB, hMOff⟩, hCurLt⟩, _hCurLeN⟩, hDLeN⟩, hPrevLeP⟩, hNextEq⟩
        have hInnEq : low2.get (cur - metaBase) 6 = a cur :=
          (hLowMeta cur hMB hMOff hCurLt).symm
        let d := low2.get (cur - metaBase) 6 * low2.get (cur - metaBase) 6
        let p := (curBase + idx) - d
        have hDLe : d ≤ curBase + idx := hDLeN
        have hPrev : prevBase ≤ p := hPrevLeP
        have hPVal : (if p < curBase then prevTree.get (p - prevBase) prevExp
            else curTree.get (p - curBase) curExp) = a p := by
          split
          · rename_i hpLt
            have hpOffLt : p - prevBase < 1 <<< prevExp := by dsimp only [p] at hpLt hPrev ⊢; omega
            exact (hPrevEq (p - prevBase) hpOffLt).symm.trans (congrArg a (by omega))
          · rename_i hpNotLt
            have hidxLt : idx < 1 <<< curExp := by
              simp only [List.length_cons] at hBound
              omega
            have hpLtCur : p - curBase < 1 <<< curExp := by dsimp only [p] at hpNotLt ⊢; omega
            exact (hCurEq (p - curBase) hpLtCur).symm.trans (congrArg a (by dsimp only [p] at hpNotLt ⊢; omega))
        refine ⟨p, ?_, ?_⟩
        · have hsqEq : d = a (a (curBase + idx)) ^ 2 := by
            dsimp only [d]
            rw [Nat.pow_two, hInnEq, hCur]
          show p + a (a (curBase + idx)) ^ 2 = curBase + idx
          dsimp only [p]
          rw [← hsqEq]
          exact Nat.sub_add_cancel hDLe
        · change a (curBase + idx + 1) = a p + 1
          rw [← hNext, hNextEq]
          exact congrArg (fun v => v + 1) hPVal
      · exact ihStep j (by omega) (by simp only [List.length_cons] at hj2 ⊢; omega) hs1 hs2
    · intro j hj1 hj2 hv1 hv2
      by_cases hjeq : j = idx
      · subst j
        have hNeed : (Nat.ble visitLoOff idx && Nat.blt idx visitHiOff) = true := by
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
          exact ⟨hv1, hv2⟩
        rw [Bool.and_eq_true] at hNeed
        rw [ite_eq_left hNeed] at hVisitB
        simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hVisitB
        rcases hVisitB with ⟨⟨⟨⟨hMB, hMOff⟩, hCurLt⟩, hFv⟩, hLv⟩
        rw [← hCur]
        have hfEq := (hFstMeta cur hMB hMOff hCurLt).symm
        have hlEq := (hLstMeta cur hMB hMOff hCurLt).symm
        refine ⟨by omega, ?_, ?_⟩
        · rw [← hfEq]; exact hFv
        · rw [← hlEq]; exact hLv
      · exact ihVisit j (by omega) (by simp only [List.length_cons] at hj2 ⊢; omega) hv1 hv2
termination_by _ xs => xs.length

theorem fusedPageScan_sound
    (a : Nat → Nat) (fstA lastA : Array Nat)
    (lowTree fTree lTree prevTree curTree : NTree)
    (lowExp visitExp prevExp curExp : Nat)
    (prevBase curBase edgeNext vBlk numVisits : Nat)
    (stepLoOff stepHiOff visitLoOff visitHiOff : Nat)
    (hExps : 5 ≤ lowExp ∧ lowExp < 32 ∧ 5 ≤ visitExp ∧ visitExp < 32 ∧ prevExp < 32 ∧ curExp < 32)
    (hBlkLow : vBlk + 1 < 1 <<< (lowExp - 5))
    (hBlkVis : vBlk + 1 < 1 <<< (visitExp - 5))
    (hNumV : fstA.size = numVisits ∧ lastA.size = numVisits)
    (hStepHi : stepHiOff ≤ 1 <<< curExp)
    (hVisitHi : visitHiOff ≤ 1 <<< curExp)
    (hPrevAdd : prevBase + (1 <<< prevExp) = curBase)
    (hLowEq : ∀ v < numVisits, a v = lowTree.get v lowExp)
    (hFstEq : ∀ v < numVisits, fstA[v]! = fTree.get v visitExp)
    (hLstEq : ∀ v < numVisits, lastA[v]! = lTree.get v visitExp)
    (hPrevEq : ∀ j < 1 <<< prevExp, a (prevBase + j) = prevTree.get j prevExp)
    (hCurEq : ∀ j < 1 <<< curExp, a (curBase + j) = curTree.get j curExp)
    (hEdge : a (curBase + (1 <<< curExp)) = edgeNext)
    (hScan : fusedPageScan lowTree fTree lTree prevTree curTree
      lowExp visitExp prevExp curExp prevBase curBase edgeNext vBlk numVisits
      stepLoOff stepHiOff visitLoOff visitHiOff = true) :
    (∀ n, curBase + stepLoOff ≤ n → n < curBase + stepHiOff → Step a n) ∧
    checkVisitsEntries a fstA lastA (curBase + visitLoOff) (visitHiOff - visitLoOff) = .ok () := by
  unfold fusedPageScan at hScan
  dsimp only at hScan
  let xs := curTree.toListAux curExp [edgeNext]
  have hLen : xs.length = (1 <<< curExp) + 1 := by
    dsimp only [xs]
    rw [toListAux_length curTree curExp [edgeNext] hExps.2.2.2.2.2]
    simp
  have hList : ∀ k, k < xs.length → listAt xs k = a (curBase + 0 + k) := by
    intro k hk
    rw [hLen] at hk
    by_cases hlt : k < 1 <<< curExp
    · dsimp only [xs]
      rw [listAt_toListAux curTree curExp [edgeNext] k hExps.2.2.2.2.2 hlt]
      exact (hCurEq k hlt).symm.trans (congrArg a (by omega))
    · have heq : k = 1 <<< curExp := by omega
      subst heq
      have hxs : xs = curTree.toListAux curExp [] ++ [edgeNext] := toListAux_append curTree curExp [edgeNext]
      have hlen0 : (curTree.toListAux curExp []).length = 1 <<< curExp := by
        simpa using toListAux_length curTree curExp [] hExps.2.2.2.2.2
      rw [hxs, listAt_append, hlen0]
      simp [listAt, hEdge]
  have hBound : 0 + (xs.length - 1) ≤ 1 <<< curExp := by omega
  have hLowMeta : ∀ v, vBlk * 32 ≤ v → v - vBlk * 32 < 64 → v < numVisits →
      a v = (windowTree6 lowTree lowExp vBlk).get (v - vBlk * 32) 6 := by
    intro v hv1 hv2 hvn
    rw [get_windowTree6 hExps.1 hExps.2.1 hBlkLow hv1 (by omega)]
    exact hLowEq v hvn
  have hFstMeta : ∀ v, vBlk * 32 ≤ v → v - vBlk * 32 < 64 → v < numVisits →
      fstA[v]! = (windowTree6 fTree visitExp vBlk).get (v - vBlk * 32) 6 := by
    intro v hv1 hv2 hvn
    rw [get_windowTree6 hExps.2.2.1 hExps.2.2.2.1 hBlkVis hv1 (by omega)]
    exact hFstEq v hvn
  have hLstMeta : ∀ v, vBlk * 32 ≤ v → v - vBlk * 32 < 64 → v < numVisits →
      lastA[v]! = (windowTree6 lTree visitExp vBlk).get (v - vBlk * 32) 6 := by
    intro v hv1 hv2 hvn
    rw [get_windowTree6 hExps.2.2.1 hExps.2.2.2.1 hBlkVis hv1 (by omega)]
    exact hLstEq v hvn
  obtain ⟨hSteps, hVisits⟩ := checkOffsetRange_sound a fstA lastA
    (windowTree6 lowTree lowExp vBlk) (windowTree6 fTree visitExp vBlk) (windowTree6 lTree visitExp vBlk)
    prevTree curTree prevExp curExp prevBase curBase (vBlk * 32) numVisits
    stepLoOff stepHiOff visitLoOff visitHiOff
    hNumV.1.symm (hNumV.1.trans hNumV.2.symm) hPrevAdd hPrevEq hCurEq
    hLowMeta hFstMeta hLstMeta 0 xs hBound hList hScan
  refine ⟨?_, ?_⟩
  · intro n hn1 hn2
    have hj : n - curBase < 0 + (xs.length - 1) := by omega
    have hs := hSteps (n - curBase) (Nat.zero_le _) hj (by omega) (by omega)
    simpa [show curBase + (n - curBase) = n by omega] using hs
  · apply entriesComplete
    intro i hi1 hi2
    by_cases hEmpty : visitHiOff ≤ visitLoOff
    · omega
    · have hiLt : i < curBase + visitHiOff := by omega
      have hj : i - curBase < 0 + (xs.length - 1) := by omega
      have hv := hVisits (i - curBase) (Nat.zero_le _) hj (by omega) (by omega)
      simpa [show curBase + (i - curBase) = i by omega] using hv

/-! ### 7. Balanced Interval Join, Monotone Visit Header & Prefix Transport -/

def mergeAdj? (a b : Nat × Nat) : Option (Nat × Nat) :=
  if a.1 + a.2 == b.1 then some (a.1, a.2 + b.2) else none

def mergeBalancedAux? : Nat → List (Nat × Nat) → Option (Nat × Nat)
  | _, [] => none
  | _, [x] => some x
  | 0, _ => none
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match mergeBalancedAux? fuel (xs.take mid), mergeBalancedAux? fuel (xs.drop mid) with
    | some l, some r => mergeAdj? l r
    | _, _ => none

def mergeBalanced? (xs : List (Nat × Nat)) : Option (Nat × Nat) :=
  mergeBalancedAux? (xs.length + 1) xs

private theorem mem_take_self {α : Type} :
    ∀ (n : Nat) (xs : List α) {x : α}, x ∈ xs.take n → x ∈ xs
  | 0, _, _, h => by simp at h
  | _ + 1, [], _, h => by simp at h
  | n + 1, a :: as, x, h => by
    simp only [List.take_succ_cons, List.mem_cons] at h
    cases h with
    | inl he => exact he ▸ List.mem_cons_self
    | inr ht => exact List.mem_cons_of_mem a (mem_take_self n as ht)

private theorem mem_drop_self {α : Type} :
    ∀ (n : Nat) (xs : List α) {x : α}, x ∈ xs.drop n → x ∈ xs
  | 0, _, _, h => by simpa using h
  | _ + 1, [], _, h => by simp at h
  | n + 1, a :: as, x, h => by
    simp only [List.drop_succ_cons] at h
    exact List.mem_cons_of_mem a (mem_drop_self n as h)

theorem mergeAdj?_reject_gap {a b : Nat × Nat} (hgap : a.1 + a.2 < b.1) :
    mergeAdj? a b = none := by
  unfold mergeAdj?
  have hne : (a.1 + a.2 == b.1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

theorem mergeAdj?_reject_dup_or_overlap {a b : Nat × Nat} (hov : b.1 < a.1 + a.2) :
    mergeAdj? a b = none := by
  unfold mergeAdj?
  have hne : (a.1 + a.2 == b.1) = false := by simp only [beq_eq_false_iff_ne]; omega
  simp [hne]

def StepShardsValid (a : Nat → Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ xs, ∀ n, p.1 ≤ n → n < p.1 + p.2 → Step a n

theorem mergeAdj?_step_sound {a : Nat → Nat} {x y z : Nat × Nat}
    (hx : ∀ n, x.1 ≤ n → n < x.1 + x.2 → Step a n)
    (hy : ∀ n, y.1 ≤ n → n < y.1 + y.2 → Step a n)
    (hm : mergeAdj? x y = some z) :
    ∀ n, z.1 ≤ n → n < z.1 + z.2 → Step a n := by
  unfold mergeAdj? at hm
  split at hm
  · rename_i heq
    have hbe : x.1 + x.2 = y.1 := by simpa [beq_iff_eq] using heq
    simp only [Option.some.injEq] at hm
    subst hm
    have hy' : ∀ n, x.1 + x.2 ≤ n → n < x.1 + (x.2 + y.2) → Step a n := by
      intro n h1 h2
      exact hy n (hbe ▸ h1) (by omega)
    exact steps_link hx hy'
  · cases hm

theorem mergeBalancedAux?_step_sound {a : Nat → Nat} :
    ∀ (fuel : Nat) (xs : List (Nat × Nat)) (res : Nat × Nat),
      StepShardsValid a xs →
      mergeBalancedAux? fuel xs = some res →
      ∀ n, res.1 ≤ n → n < res.1 + res.2 → Step a n
  | fuel, [], _, _, hm => by cases fuel <;> simp [mergeBalancedAux?] at hm
  | fuel, [x], _, hv, hm => by
    cases fuel with
    | zero => simp only [mergeBalancedAux?, Option.some.injEq] at hm; subst hm; exact hv x List.mem_cons_self
    | succ _ => simp only [mergeBalancedAux?, Option.some.injEq] at hm; subst hm; exact hv x List.mem_cons_self
  | 0, _ :: _ :: _, _, _, hm => by simp [mergeBalancedAux?] at hm
  | fuel + 1, x :: y :: xs, res, hv, hm => by
    let all := x :: y :: xs
    let mid := all.length / 2
    have hvl : StepShardsValid a (all.take mid) := fun p hp => hv p (mem_take_self mid all hp)
    have hvr : StepShardsValid a (all.drop mid) := fun p hp => hv p (mem_drop_self mid all hp)
    change (match mergeBalancedAux? fuel (all.take mid), mergeBalancedAux? fuel (all.drop mid) with
      | some l, some r => mergeAdj? l r
      | _, _ => none) = some res at hm
    cases hl : mergeBalancedAux? fuel (all.take mid) with
    | none => simp [hl] at hm
    | some l =>
      cases hr : mergeBalancedAux? fuel (all.drop mid) with
      | none => simp [hl, hr] at hm
      | some r =>
        have hm' : mergeAdj? l r = some res := by simpa [hl, hr] using hm
        exact mergeAdj?_step_sound (mergeBalancedAux?_step_sound fuel _ l hvl hl)
          (mergeBalancedAux?_step_sound fuel _ r hvr hr) hm'

theorem mergeStepBalanced?_sound {a : Nat → Nat} {xs : List (Nat × Nat)} {res : Nat × Nat}
    (hv : StepShardsValid a xs) (hm : mergeBalanced? xs = some res) :
    ∀ n, res.1 ≤ n → n < res.1 + res.2 → Step a n :=
  mergeBalancedAux?_step_sound (xs.length + 1) xs res hv hm

def VisitShardsValid (a : Nat → Nat) (first lastLe : Array Nat) (xs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ xs, checkVisitsEntries a first lastLe p.1 p.2 = .ok ()

theorem mergeAdj?_visit_sound {a : Nat → Nat} {first lastLe : Array Nat} {x y z : Nat × Nat}
    (hx : checkVisitsEntries a first lastLe x.1 x.2 = .ok ())
    (hy : checkVisitsEntries a first lastLe y.1 y.2 = .ok ())
    (hm : mergeAdj? x y = some z) :
    checkVisitsEntries a first lastLe z.1 z.2 = .ok () := by
  unfold mergeAdj? at hm
  split at hm
  · rename_i heq
    have hbe : x.1 + x.2 = y.1 := by simpa [beq_iff_eq] using heq
    simp only [Option.some.injEq] at hm
    subst hm
    have hy' : checkVisitsEntries a first lastLe (x.1 + x.2) ((x.1 + x.2 + y.2) - (x.1 + x.2)) = .ok () := by
      have hsub : (x.1 + x.2 + y.2) - (x.1 + x.2) = y.2 := by omega
      rw [hsub, hbe]; exact hy
    have hx' : checkVisitsEntries a first lastLe x.1 ((x.1 + x.2) - x.1) = .ok () := by
      have hsub : (x.1 + x.2) - x.1 = x.2 := by omega
      rw [hsub]; exact hx
    have hres := joinVisits (lo := x.1) (mid := x.1 + x.2) (hi := x.1 + x.2 + y.2) hx' hy'
    have hspan : (x.1 + x.2 + y.2) - x.1 = x.2 + y.2 := by omega
    rw [hspan] at hres
    exact hres
  · cases hm

theorem mergeBalancedAux?_visit_sound {a : Nat → Nat} {first lastLe : Array Nat} :
    ∀ (fuel : Nat) (xs : List (Nat × Nat)) (res : Nat × Nat),
      VisitShardsValid a first lastLe xs →
      mergeBalancedAux? fuel xs = some res →
      checkVisitsEntries a first lastLe res.1 res.2 = .ok ()
  | fuel, [], _, _, hm => by cases fuel <;> simp [mergeBalancedAux?] at hm
  | fuel, [x], _, hv, hm => by
    cases fuel with
    | zero => simp only [mergeBalancedAux?, Option.some.injEq] at hm; subst hm; exact hv x List.mem_cons_self
    | succ _ => simp only [mergeBalancedAux?, Option.some.injEq] at hm; subst hm; exact hv x List.mem_cons_self
  | 0, _ :: _ :: _, _, _, hm => by simp [mergeBalancedAux?] at hm
  | fuel + 1, x :: y :: xs, res, hv, hm => by
    let all := x :: y :: xs
    let mid := all.length / 2
    have hvl : VisitShardsValid a first lastLe (all.take mid) := fun p hp => hv p (mem_take_self mid all hp)
    have hvr : VisitShardsValid a first lastLe (all.drop mid) := fun p hp => hv p (mem_drop_self mid all hp)
    change (match mergeBalancedAux? fuel (all.take mid), mergeBalancedAux? fuel (all.drop mid) with
      | some l, some r => mergeAdj? l r
      | _, _ => none) = some res at hm
    cases hl : mergeBalancedAux? fuel (all.take mid) with
    | none => simp [hl] at hm
    | some l =>
      cases hr : mergeBalancedAux? fuel (all.drop mid) with
      | none => simp [hl, hr] at hm
      | some r =>
        have hm' : mergeAdj? l r = some res := by simpa [hl, hr] using hm
        exact mergeAdj?_visit_sound (mergeBalancedAux?_visit_sound fuel _ l hvl hl)
          (mergeBalancedAux?_visit_sound fuel _ r hvr hr) hm'

theorem mergeVisitBalanced?_sound {a : Nat → Nat} {first lastLe : Array Nat}
    {xs : List (Nat × Nat)} {res : Nat × Nat}
    (hv : VisitShardsValid a first lastLe xs) (hm : mergeBalanced? xs = some res) :
    checkVisitsEntries a first lastLe res.1 res.2 = .ok () :=
  mergeBalancedAux?_visit_sound (xs.length + 1) xs res hv hm

def stepsComplete? (S : Nat) (xs : List (Nat × Nat)) : Bool :=
  match mergeBalanced? xs with
  | some p => (p.1 == 0) && (p.2 == S)
  | none => false

def visitsComplete? (S : Nat) (xs : List (Nat × Nat)) : Bool :=
  match mergeBalanced? xs with
  | some p => (p.1 == 0) && (p.2 == S + 1)
  | none => false

theorem stepsComplete?_sound {a : Nat → Nat} {S : Nat} {xs : List (Nat × Nat)}
    (hv : StepShardsValid a xs) (hc : stepsComplete? S xs = true) :
    ∀ n, 0 ≤ n → n < S → Step a n := by
  unfold stepsComplete? at hc
  cases hm : mergeBalanced? xs with
  | none => simp [hm] at hc
  | some p =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq] at hc
    have hp := mergeStepBalanced?_sound hv hm
    rcases hc with ⟨hp1, hp2⟩
    intro n hn1 hn2
    exact hp n (by omega) (by omega)

theorem visitsComplete?_sound {a : Nat → Nat} {first lastLe : Array Nat} {S : Nat}
    {xs : List (Nat × Nat)}
    (hv : VisitShardsValid a first lastLe xs) (hc : visitsComplete? S xs = true) :
    checkVisitsEntries a first lastLe 0 (S + 1) = .ok () := by
  unfold visitsComplete? at hc
  cases hm : mergeBalanced? xs with
  | none => simp [hm] at hc
  | some p =>
    simp only [hm, Bool.and_eq_true, beq_iff_eq] at hc
    have hp := mergeVisitBalanced?_sound hv hm
    rcases hc with ⟨hp1, hp2⟩
    rw [hp1, hp2] at hp
    exact hp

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
    · subst z; exact h'.1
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

theorem prefix_copy_core {a b : Nat → Nat} {S : Nat} (ha : Prefix a S)
    (eq : ∀ i ≤ S, b i = a i) : Prefix b S := by
  refine ⟨(eq 0 (Nat.zero_le S)).trans ha.1, ?_⟩
  intro n hn
  have hnS : n ≤ S := Nat.le_of_lt hn
  have hin : a n ≤ S := Nat.le_trans (ha.bound n hnS) hnS
  obtain ⟨p, hsum, hv⟩ := ha.2 n hn
  have hp : p ≤ S := by omega
  refine ⟨p, ?_, ?_⟩
  · rw [eq n hnS, eq (a n) hin]; exact hsum
  · rw [eq (n + 1) (by omega), eq p hp]; exact hv

theorem prefix_join_core {a b : Nat → Nat} {S U : Nat} (ha : Prefix a S)
    (eq : ∀ i ≤ S, b i = a i) (ext : ∀ n, S ≤ n → n < U → Step b n) :
    Prefix b U := by
  have h := prefix_copy_core ha eq
  refine ⟨h.1, ?_⟩
  intro n hn
  by_cases hs : n < S
  · exact h.2 n hs
  · exact ext n (by omega) hn

theorem oldVisits_transport_core {a b : Nat → Nat} {f l f' l' : Array Nat} {S : Nat}
    (h : checkVisitsEntries a f l 0 (S + 1) = .ok ())
    (eq : ∀ i ≤ S, b i = a i)
    (newFirst : ∀ v < f.size, v < f'.size ∧ f'[v]! = f[v]!)
    (newLast : ∀ v < f.size, l[v]! ≤ l'[v]!) :
    checkVisitsEntries b f' l' 0 (S + 1) = .ok () := by
  apply entriesComplete
  intro i hi1 hi2
  have eqi := eq i (by omega)
  obtain ⟨hV, hF, hL⟩ := checkVisitsEntries_sound a f l 0 (S + 1) h i hi1 hi2
  rw [eqi]
  obtain ⟨hs, hf⟩ := newFirst (a i) hV
  refine ⟨hs, ?_, Nat.le_trans hL (newLast (a i) hV)⟩
  rwa [hf]

def checkListPrefixEq (f : Nat → Nat) (base cnt : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | idx, x :: xs =>
    if idx < cnt then (f (base + idx) == x) && checkListPrefixEq f base cnt (idx + 1) xs
    else true

theorem checkListPrefixEq_sound (f : Nat → Nat) (base cnt : Nat) :
    ∀ (idx : Nat) (xs : List Nat),
      cnt ≤ idx + xs.length →
      checkListPrefixEq f base cnt idx xs = true →
      ∀ j, idx ≤ j → j < cnt → f (base + j) = listAt xs (j - idx)
  | idx, [], hlen, _, j, hj1, hj2 => by simp at hlen; omega
  | idx, x :: xs, hlen, hchk, j, hj1, hj2 => by
    unfold checkListPrefixEq at hchk
    have hilt : idx < cnt := by omega
    rw [ite_eq_left hilt] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hjeq : j = idx
    · subst hjeq
      simp only [Nat.sub_self, listAt]
      exact hchk.1
    · have hrec := checkListPrefixEq_sound f base cnt (idx + 1) xs
        (by simp only [List.length_cons] at hlen; omega) hchk.2 j (by omega) hj2
      have hsub : j - idx = (j - (idx + 1)) + 1 := by omega
      rw [hsub]
      exact hrec

def checkTreePrefixEq (f : Nat → Nat) (base cnt : Nat) (t : NTree) (h : Nat) : Bool :=
  checkListPrefixEq f base cnt 0 (t.toListAux h [])

theorem checkTreePrefixEq_sound {f : Nat → Nat} {base cnt : Nat} {t : NTree} {h : Nat}
    (hh : h < 32) (hcnt : cnt ≤ 1 <<< h)
    (hchk : checkTreePrefixEq f base cnt t h = true) :
    ∀ j < cnt, f (base + j) = t.get j h := by
  have hlen : cnt ≤ 0 + (t.toListAux h []).length := by
    rw [toListAux_length t h [] hh]
    omega
  have hs := checkListPrefixEq_sound f base cnt 0 (t.toListAux h []) hlen hchk
  intro j hj
  have eq1 := hs j (Nat.zero_le j) hj
  simpa only [Nat.sub_zero, listAt_toListAux t h [] j hh (by omega)] using eq1

#print axioms get_subtreeAt
#print axioms get_windowTree6
#print axioms array_eq_tree_of_zipEq
#print axioms fusedPageScan_sound
#print axioms stepsComplete?_sound
#print axioms visitsComplete?_sound
#print axioms headerFromParts
#print axioms prefix_join_core
#print axioms oldVisits_transport_core
#print axioms checkTreePrefixEq_sound

end Mr002F37SeedPilot

