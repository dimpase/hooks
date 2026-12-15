import HookMathlib.SpechtExpansion
import HookMathlib.ExpansionMatrix
import HookMathlib.MatrixDefs

/-!
# Signed characters indexed by the matrix plans

Keeping the permutation attached to each plan accounts for repeated
terms even when two plans prescribe identical margins.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti

variable {n : ℕ}

/-- The class function equality with the indexing of the matrix formula. -/
theorem spechtClass_eq_matrix (μ : Nat.Partition n) :
    ClassFunction.ofCharacter (spechtModuleℂ μ).ρ =
      ∑ P ∈ Hooks.allowedPlans n (coordinates μ),
        Hooks.sign (coordinates μ) P • youngClass n Hooks.mark (Hooks.margin (coordinates μ) P) := by
  apply ch_injective n
  rw [ch_specht, schur_eq_matrix_plans, map_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [map_zsmul, zsmul_eq_mul, ch_young _ _ (sum_matrix_margin μ P (Hooks.mem_allowedPlans.mp hP))]

/-- The integer Specht character in the notation of equation (1.1). -/
theorem specht_eq_matrix (μ : Nat.Partition n) (g : Perm (Fin n)) :
    spechtChar μ g = Hooks.expandedChar n (coordinates μ) g := by
  apply Int.cast_injective (α := ℂ)
  rw [← atPerm_specht, spechtClass_eq_matrix, map_sum]
  simp only [Hooks.expandedChar, map_zsmul, atPerm_young, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]

end HookLean.Young
