import HookMathlib.CornerSubsets
import HookMathlib.RestrictionLR

/-!
# Pairing a row and a column in two Littlewood–Richardson products

The two Pieri rules make the simultaneous product a corner-subset
indicator. This does not require separation or a bound on the rank.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset TauCeti
open scoped Classical

variable {m j : ℕ} (μ : (m+j).Partition) (α : m.Partition)

theorem lr_single_row :
    lr μ α (Nat.Partition.indiscrete j) =
      if (ofPartition μ).InterlacedBy (ofPartition α) then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [lr_eq_schur, stableSchur_indiscrete, stableSymmetricMul_stableSchur_stableHsymm]
  simp only [map_sum, ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, -interlacedBy_iff]

theorem lr_single_column :
    lr μ α (Nat.Partition.ones j) =
      if (ofPartition μ).IsVerticalStrip (ofPartition α) then 1 else 0 := by
  apply Nat.cast_injective (R := ℂ)
  rw [lr_eq_schur, stableSchur_ones, stableSymmetricMul_stableSchur_stableEsymm]
  simp only [map_sum, ← stableSchurBasis_apply, Module.Basis.repr_self, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, -isVerticalStrip_iff]

/-- Pair a single row with a single column in the two restrictions. -/
theorem lr_row_column :
    ∑ α : m.Partition, (lr μ α (Nat.Partition.indiscrete j) : ℤ) *
      lr μ α (Nat.Partition.ones j) = ((ofPartition μ).corners.card.choose j : ℤ) := by
  rw [← count_corner_subsets μ, ← sum_boole]
  refine sum_congr rfl fun α _ => ?_
  rw [lr_single_row, lr_single_column]
  by_cases h : (ofPartition μ).InterlacedBy (ofPartition α) <;>
    by_cases v : (ofPartition μ).IsVerticalStrip (ofPartition α) <;>
    simp [h, v, -interlacedBy_iff, -isVerticalStrip_iff]

end HookLean.Young
