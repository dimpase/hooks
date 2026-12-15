import HookMathlib.Multiplicity
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex

/-!
# The complex Specht multiplicity

This is the representation-theoretic target of the algorithms. Neither the
array formula nor a character sum is used to define the coefficient.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti Representation

variable {n : ℕ}

/-- The dimension of Hom over the complex symmetric group, with the
third Specht module as source and the tensor product as target. -/
def kronecker (μ ν ξ : Nat.Partition n) : ℕ :=
  Symmetric.multiplicity (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ (spechtModuleℂ ξ).ρ

theorem spechtChar_inv (μ : Nat.Partition n) (g : Perm (Fin n)) :
    spechtChar μ g⁻¹ = spechtChar μ g :=
  spechtChar_eq_of_isConj μ (Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv g))

/-- The integer character average with its denominator cleared. -/
theorem specht_product_sum (μ ν ξ : Nat.Partition n) :
    ∑ g, spechtChar μ g * spechtChar ν g * spechtChar ξ g =
      (n.factorial : ℤ) * kronecker μ ν ξ := by
  have hn : (Nat.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  have h := card_inv_mul_sum_char_mul_char_eq_finrank (spechtModuleℂ ξ).ρ
    (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)
  have hc := congrArg (fun z : ℂ => (Nat.card (Perm (Fin n)) : ℂ) * z) h
  rw [mul_inv_cancel_left₀ hn, char_tensor, Nat.card_perm, Nat.card_fin] at hc
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  refine Eq.trans ?_ hc
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [Int.cast_mul, Pi.mul_apply, FDRep.character_ρ, character_spechtModuleℂ_intCast,
    spechtChar_inv]

theorem kronecker_swap (μ ν ξ : Nat.Partition n) :
    kronecker μ ν ξ = kronecker ν μ ξ := by
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum, ← specht_product_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm (spechtChar μ _)]

theorem kronecker_rotate (μ ν ξ : Nat.Partition n) :
    kronecker μ ν ξ = kronecker ν ξ μ := by
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum, ← specht_product_sum]
  exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end HookLean.Young
