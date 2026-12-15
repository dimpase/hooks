import HookMathlib.HookFormula
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Transposition and the endpoints of the hook list

Twisting two factors by the sign leaves the multiplicity unchanged.
This exchanges the arm and leg in a hook. The one-row and one-column
constituents are the two orthogonality tests.
-/

noncomputable section
namespace HookLean.Young

open TauCeti YoungDiagram
variable {n : ℕ}

@[simp]
theorem rank_conjugate (μ : Nat.Partition n) : rank μ.conjugate = rank μ := by
  rw [rank, ofPartition_conjugate, durfeeSize_transpose]

theorem kronecker_conjugate (μ ν ξ : Nat.Partition n) :
    kronecker μ ν.conjugate ξ.conjugate = kronecker μ ν ξ := by
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum, ← specht_product_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [spechtChar_conjugate, spechtChar_conjugate, mul_assoc (spechtChar μ g),
    mul_mul_mul_comm (Equiv.Perm.sign g : ℤ), Int.units_coe_mul_self, one_mul, mul_assoc]

theorem conjugate_hook {a : ℕ} (ha : a < n) :
    (hookPartition n a ha).conjugate = hookPartition n (n-1-a) (by omega) := by
  apply ofPartition_injective
  rw [ofPartition_conjugate, hookPartition, hookPartition, ofPartition_toPartition,
    ofPartition_toPartition, transpose_hookDiagram, show n-1-(n-1-a) = a by omega]

theorem kronecker_hook_reverse (μ ν : Nat.Partition n) {a : ℕ} (ha : a < n) :
    kronecker μ ν (hookPartition n a ha) =
      kronecker μ ν.conjugate (hookPartition n (n-1-a) (by omega)) := by
  rw [← conjugate_hook ha, kronecker_conjugate]

theorem kronecker_indiscrete (μ ν : Nat.Partition n) :
    kronecker μ ν (Nat.Partition.indiscrete n) = if μ = ν then 1 else 0 := by
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum]
  simp only [spechtChar_indiscrete, mul_one, sum_perm_spechtChar_mul_spechtChar]
  split <;> simp

theorem kronecker_hook_zero (μ ν : Nat.Partition n) (hn : 0 < n) :
    kronecker μ ν (hookPartition n 0 hn) = if μ = ν then 1 else 0 := by
  obtain _ | m := n
  · omega
  rw [hookPartition_zero, kronecker_indiscrete]

theorem kronecker_hook_last (μ ν : Nat.Partition n) (hn : 0 < n) :
    kronecker μ ν (hookPartition n (n-1) (by omega)) = if μ = ν.conjugate then 1 else 0 := by
  rw [kronecker_hook_reverse]
  simpa only [Nat.sub_self] using kronecker_hook_zero μ ν.conjugate hn

end HookLean.Young
