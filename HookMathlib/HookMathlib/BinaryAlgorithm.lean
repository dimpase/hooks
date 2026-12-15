import HookMathlib.BinaryAnswers

/-!
# Theorem 1.1 with binary input and output

Only ordinary Frobenius-coordinate tapes are passed to the algorithms.
The total cost is a sum of charges in the indexed bit model of
`HookLean.BitModel`. The auxiliary bound k is used in the estimate
alone. For a fixed multiplier constant C there is a single exponent
independent of all sizes, rank bounds, partitions and presentations.
-/

noncomputable section
namespace HookLean.Young
open BitModel TreeWork

variable {n k : ℕ} {x y z : Packed.Bits.Axis} {μ ν ξ : Nat.Partition n}

theorem binary_single_le (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    let j := Binary.bound x y z
    (Binary.single x y z).2 ≤ (Binary.overhead j + singleFactor j) * (bits n)^2 := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hf⟩ := h.dm
  have hj := Binary.positive x y z
  have ht : bits n ≤ (bits n)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply Binary.run_le Binary.direct Output.format h ht
  · rw [Binary.direct_eq]
    exact binarySingle_le _ hj _ _ _ hd he hf n
  · rw [direct_word hn hj hd he hf]
    exact (Binary.emit_single _ _ _ _ (width_value hn hj hd he hf) ht).2

theorem binary_fast_le {f : BinaryWord.Multiplier} {C : ℕ} (hm : BinaryWord.FastMultiplier f C)
    (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    let j := Binary.bound x y z
    (Binary.fast f x y z).2 ≤ (Binary.overhead j + binaryFactor C j) * treeLength n := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hf⟩ := h.dm
  have hj := Binary.positive x y z
  have ht : bits n ≤ treeLength n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  apply Binary.run_le (Binary.product f) Output.format h ht
  · rw [Binary.product_eq]
    exact binaryFast_le hm _ hj _ _ _ hd he hf n
  · rw [product_word hm hn hj hd he hf]
    exact (Binary.emit_single _ _ _ _ (width_value hn hj hd he hf) ht).2

theorem binary_hooks_le (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) :
    let j := Binary.bound x y []
    (Binary.hooks x y).2 ≤ (Binary.overhead j + listFactor j) * (n*bits n) := by
  have h := two_coordinates hx hy
  obtain ⟨hd,he,_⟩ := h.dm
  have hj := Binary.positive x y []
  apply Binary.run_le Binary.batch Output.formatList h (Nat.le_mul_of_pos_left _ hn)
  · rw [Binary.batch_eq, ← Nat.mul_assoc]
    exact binaryHooks_le _ hj _ _ hd he n hn.ne'
  · rw [batch_words hn hj hd he]
    exact (Binary.emit_list _ _ _ hn (List.length_ofFn) (width_list hn hj hd he)).2

private theorem rank_bound (hk : 0 < k) (hμ : rank μ ≤ k) (hν : rank ν ≤ k)
    (hξ : rank ξ ≤ k) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    Binary.bound x y z ≤ k :=
  (Binary.bounds hx hy hz hk (by rwa [length_axis]) (by rwa [length_axis])
    (by rwa [length_axis])).2.2.2

/-- **Theorem 1.1**, including normalization, sequential carry-table reads,
binary multiplication, summation, and emission of unsigned answers.
Only the fast alternative uses the multiplier hypothesis. -/
theorem binary_algorithm (C : ℕ) :
    ∃ A : ℕ, ∀ (k n : ℕ), 0 < k → 0 < n →
      let K := 2^(A*(k*bits k))
      (∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        ∀ x y z, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          Input.Represents z (axis ξ) →
        let v := Binary.single x y z
        v.1 = Binary.digits (kronecker μ ν ξ) ∧ v.2 ≤ K * (bits n)^2) ∧
      (∀ f, BinaryWord.FastMultiplier f C →
        ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
          ∀ x y z, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
            Input.Represents z (axis ξ) →
          let v := Binary.fast f x y z
          v.1 = Binary.digits (kronecker μ ν ξ) ∧ v.2 ≤ K * treeLength n) ∧
      (∀ μ ν : Nat.Partition n, rank μ ≤ k → rank ν ≤ k →
        ∀ x y, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
        let v := Binary.hooks x y
        v.1 = (hookAnswers μ ν).map Binary.digits ∧ v.2 ≤ K * n * bits n) := by
  obtain ⟨A,hA⟩ := Binary.uniform C
  refine ⟨A,fun k n hk hn => ⟨?_,?_,?_⟩⟩
  · intro μ ν ξ hμ hν hξ x y z hx hy hz
    have hj := rank_bound hk hμ hν hξ hx hy hz
    exact ⟨binary_single hn hx hy hz, (binary_single_le hn hx hy hz).trans
      (Nat.mul_le_mul_right _ (((hA _ (Binary.positive x y z)).1).trans
        (Binary.exp_mono A hj)))⟩
  · intro f hm μ ν ξ hμ hν hξ x y z hx hy hz
    have hj := rank_bound hk hμ hν hξ hx hy hz
    exact ⟨binary_fast hm hn hx hy hz, (binary_fast_le hm hn hx hy hz).trans
      (Nat.mul_le_mul_right _ (((hA _ (Binary.positive x y z)).2.1).trans
        (Binary.exp_mono A hj)))⟩
  · intro μ ν hμ hν x y hx hy
    have hj := (Binary.bounds hx hy .nil hk (by rwa [length_axis]) (by rwa [length_axis])
      (Nat.zero_le _)).2.2.2
    refine ⟨binary_hooks hn hx hy, ?_⟩
    rw [Nat.mul_assoc _ n]
    exact (binary_hooks_le hn hx hy).trans
      (Nat.mul_le_mul_right _ (((hA _ (Binary.positive x y [])).2.2).trans
        (Binary.exp_mono A hj)))

end HookLean.Young
