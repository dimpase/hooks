import HookMathlib.Expansion
import HookMathlib.ExpansionMatrixPlans

/-!
# Signed Young expansion with the indices of the hook polynomial

For arbitrary partitions, the finite plan sets used by `Hooks.witnesses`
expand the Schur function in the ring of symmetric functions.
-/

namespace HookLean.Young

open Paired TauCeti YoungDiagram

variable {n : ℕ}

/-- The Durfee rank of a partition. -/
abbrev rank (μ : Nat.Partition n) : ℕ := (ofPartition μ).durfeeSize

/-- The arm and leg functions used by the matrix formula. -/
def coordinates (μ : Nat.Partition n) : Hooks.Coordinates (rank μ) where
  arm i := (ofPartition μ).armLength (i, i)
  leg i := (ofPartition μ).legLength (i, i)

theorem rank_pos (μ : Nat.Partition n) (hn : 0 < n) : 0 < rank μ := by
  by_contra h
  have he : axis μ = [] :=
    List.length_eq_zero_iff.mp ((length_axis μ).trans (Nat.eq_zero_of_not_pos h))
  have hs := size_axis μ
  rw [he] at hs
  exact hn.ne hs

theorem sum_coordinates (μ : Nat.Partition n) :
    (∑ i, ((coordinates μ).arm i + (coordinates μ).leg i + 1)) = n := by
  have hs := size_axis μ
  rw [axis_ofFn, size, List.map_ofFn, List.sum_ofFn] at hs
  exact hs

theorem sum_matrix_margin (μ : Nat.Partition n) (P : Hooks.Plan (rank μ) n)
    (hP : Hooks.allowed (coordinates μ) P) :
    (∑ i, Hooks.margin (coordinates μ) P i) = n :=
  (sum_matrix_margin_eq (coordinates μ) P hP).trans (sum_coordinates μ)

theorem leg_le (μ : Nat.Partition n) (i : Fin (rank μ)) :
    (coordinates μ).leg i ≤ n := by
  have h := Finset.single_le_sum
    (f := fun j => (coordinates μ).arm j + (coordinates μ).leg j + 1)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [sum_coordinates μ] at h
  omega

/-- The matrix formula's `allowedPlans`, with exactly the signs and margins
used in `Hooks.witnesses`, give the signed Young expansion of a Schur function. -/
theorem schur_eq_matrix_plans (R : Type*) [CommRing R] (μ : Nat.Partition n) :
    (DirectSum.of _ n (stableSchur R μ) : SymmetricFunction R) =
      ∑ P ∈ Hooks.allowedPlans n (coordinates μ),
        (Hooks.sign (coordinates μ) P : SymmetricFunction R) *
          ∏ i, if Hooks.mark i then
            DirectSum.of _ (Hooks.margin (coordinates μ) P i)
              (stableEsymm R (Hooks.margin (coordinates μ) P i))
          else DirectSum.of _ (Hooks.margin (coordinates μ) P i)
              (stableHsymm R (Hooks.margin (coordinates μ) P i)) := by
  exact (schur_eq_det R μ).trans (det_eq_matrix_plans (coordinates μ) (leg_le μ)
    (hookSchur R) (completeSymm R) (elementarySymm R) (hookSchur_eq_sum R))

end HookLean.Young
