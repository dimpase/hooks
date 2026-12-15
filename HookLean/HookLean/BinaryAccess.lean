import HookLean.BinaryEntry

/-!
# Address and traversal budgets inside the binary product tree

An entry in a column-major matrix uses two sequential scans with
counters of at most W+1 bits. A position in the list of L leaves needs I = bits L
bits. Matrix products also use a linear pass over each stored word.
These estimates give enough budget for the list split and the data
movement even for very short blocks near the leaves.
-/

namespace HookLean.BitModel.Index
open TreeWork

/-- Width used for a combined position and local address. -/
def pointer (k n : Nat) := addressBits k + bits (bits n) + 1

theorem pointer_scan_le (k n : Nat) :
    16*pointer k n + scanRate (addressBits k) ≤ leafWord k n := by
  let W := addressBits k
  let I := bits (bits n)
  have hi : 0 < I := Nat.succ_pos _
  have h₁ := Nat.le_mul_of_pos_right (W+1) hi
  have h₂ := Nat.le_mul_of_pos_left I (Nat.succ_pos W)
  change I ≤ (W+1)*I at h₂
  have h₃ : W+1 ≤ (6*k+1)^2 * (W+1)^2 := by
    have hp := Nat.succ_pos (6*k)
    rw [Nat.pow_two (W+1)]
    exact Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      (Nat.le_mul_of_pos_left _ (Nat.pow_pos hp))
  have h₄ : 32*(W+1)*I ≤ localBase k * I :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_trans h₃ (Nat.le_add_right _ _)))
  rw [Nat.mul_assoc] at h₄
  rw [leafWord, leafBase, Nat.add_mul]
  apply Nat.add_le_add
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ (localBase_le k))
    change 16*(W+I+1) ≤ localBase k * I
    omega
  · exact Nat.le_mul_of_pos_right _ hi

theorem pointer_le (k n : Nat) : 16*pointer k n ≤ leafWord k n :=
  Nat.le_trans (Nat.le_add_right _ _) (pointer_scan_le k n)

theorem matrix_index {m k : Nat} (hk : 0 < k) (hm : m ≤ 6*k)
    (i : Fin ((8*k^2)^m)) : i.val < 2^addressBits k :=
  Nat.lt_of_lt_of_le i.isLt (carry_space hk hm).box

/-- The list length, drop and take visit at most t + 2⌊t/2⌋ cells.
The four further operations allow branching, saving both sublists,
and returning the result. -/
def splitCost (k n t : Nat) := (t+t/2+t/2+4) * pointer k n

/-- Moving two arguments by sequential reads, sign extension and writing
a result. The six indices include a row and a column per access. -/
def moveCost (k n s : Nat) := 6*pointer k n + 6*s + scanRate (addressBits k)*s

theorem move_le (k n : Nat) {s : Nat} (hs : 0 < s) : moveCost k n s ≤ leafWord k n*s := by
  have hp : 0 < pointer k n := Nat.succ_pos _
  have h := Nat.mul_le_mul_right s (pointer_scan_le k n)
  rw [Nat.add_mul, Nat.mul_assoc 16] at h
  have := Nat.le_mul_of_pos_left s hp
  have := Nat.le_mul_of_pos_right (pointer k n) hs
  unfold moveCost
  omega

/-- For every summand in a product of stored carry matrices, both
sequential lookups and the remaining data movement fit the price
`U*s` used by `BinaryWord.dotBits` with `U = leafWord k n`. -/
theorem summand_access_le {k m s a b : Nat} (n : Nat) (hk : 0 < k) (hm : m ≤ 6*k)
    (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) (A B : BinaryWord.Matrix)
    (i j r : Fin ((8*k^2)^m)) :
    6*pointer k n + 6*s +
      ((BinaryWord.readMatrix a A i r).2 + (BinaryWord.readMatrix b B r j).2) ≤
      leafWord k n*s := by
  apply Nat.le_trans _ (move_le k n hs)
  apply Nat.add_le_add_left
  have hq := (carry_space hk hm).box
  have h₁ := BinaryWord.readMatrix_le hq ha A i r
  have h₂ := BinaryWord.readMatrix_le hq hb B r j
  have h := Nat.le_mul_of_pos_right (passCost (addressBits k)) hs
  rw [Nat.mul_succ] at h₁ h₂
  rw [scanRate, Nat.mul_assoc]
  omega

/-- Besides the charge per summand in the dot product, each internal
node can pay for traversals and three whole matrix transfers. -/
theorem combine_le (k n : Nat) {q t : Nat} (hq : 0 < q) (ht : 1 < t) (N : Nat) :
    splitCost k n t + q^2 * moveCost k n (precision N t) ≤
      q^3 * (leafWord k n * precision N t) := by
  let s := precision N t
  have hm : t ≤ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hs : 0 < s := by omega
  have h := Nat.mul_le_mul_right s (pointer_scan_le k n)
  rw [Nat.add_mul, Nat.mul_assoc 16] at h
  have := Nat.le_mul_of_pos_left s (show 0 < pointer k n from Nat.succ_pos _)
  have := Nat.le_mul_of_pos_right (pointer k n) hs
  have hb : splitCost k n t ≤ 4*s*pointer k n := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_assoc, Nat.mul_comm s] at hb
  have hc : splitCost k n t + moveCost k n s ≤ leafWord k n*s := by
    unfold moveCost
    omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left (q^3) hc)
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.pow_pos hq))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hq (by decide)))

end HookLean.BitModel.Index
