import HookLean.QuadraticCost
import HookMathlib.BinaryOptimal

/-!
# The balanced algorithm with no external arithmetic assumption

A quadratic implementation of scalar multiplication gives a quadratic
cost in the input bit length for the balanced tree too. The tree has
logarithmic depth, but the sum of squared block lengths is quadratic.
-/

noncomputable section
namespace HookLean.Young
open BinaryWord BitModel TreeWork

variable {n : ℕ} {x y z : Packed.Bits.Axis} {μ ν ξ : Nat.Partition n}

theorem binary_quadratic_le {f : Multiplier} {C : ℕ} (hm : Contract f (squarePrice C))
    (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    let j := Binary.bound x y z
    (Binary.fast f x y z).2 ≤ (Binary.overhead j + quadraticFactor C j) * (bits n)^2 := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hf⟩ := h.dm
  have hj := Binary.positive x y z
  have ht : bits n ≤ (bits n)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply Binary.run_le (Binary.product f) Output.format h ht
  · rw [Binary.product_eq]
    exact quadratic_le hm _ hj _ _ _ hd he hf n
  · rw [product_word hm hn hj hd he hf]
    exact (Binary.emit_single _ _ _ _ (width_value hn hj hd he hf) ht).2

/-- A concrete deterministic balanced multiplication algorithm. Both its
answer and its quadratic cost bound use only the verified shift-and-add
method. The common constant is independent of rank and input size. -/
theorem binary_schoolbook_algorithm :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        ∀ x y z, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          Input.Represents z (axis ξ) →
        let v := Binary.fast schoolbook x y z
        v.1 = Binary.digits (kronecker μ ν ξ) ∧
          v.2 ≤ 2^(A*(k*Nat.clog 2 (k+1))) * (Nat.clog 2 (n+1))^2 := by
  obtain ⟨A,hA⟩ := Binary.overhead_rank.add (quadratic_rank 20)
  refine ⟨A, fun k n hk hn μ ν ξ hμ hν hξ x y z hx hy hz => ?_⟩
  have hj := (Binary.bounds hx hy hz hk (by rwa [length_axis]) (by rwa [length_axis])
    (by rwa [length_axis])).2.2.2
  rw [← bits_eq_clog hk, ← bits_eq_clog hn]
  exact ⟨binary_schoolbook hn hx hy hz,
    (binary_quadratic_le (C := 20) schoolbook_contract hn hx hy hz).trans
      (Nat.mul_le_mul_right _ ((hA _ (Binary.positive x y z)).trans (Binary.exp_mono A hj)))⟩

end HookLean.Young
