import HookMathlib.ExpansionAxis
import HookMathlib.ExpansionPlans
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Giambelli
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Signed Young expansion in the ring of symmetric functions

The diagonal hooks give the Giambelli determinant. For each of its terms
the hook expansion selects the size of the sign block in every pair.
Both orders of summation are the ones used by the carry calculation.
-/

noncomputable section
namespace HookLean.Young

open Paired TauCeti TauCeti.SymmetricFunction YoungDiagram

variable (R : Type*) [CommRing R]

/-- The Schur function of the hook with arm `p` and leg `q`. -/
def hookSchur (p q : ℕ) : SymmetricFunction R :=
  DirectSum.of _ (hookDiagram p q).card (stableSchur R (shapePartition (hookDiagram p q)))

/-- A complete symmetric function in the graded ring. -/
def completeSymm (m : ℕ) : SymmetricFunction R :=
  DirectSum.of _ m (stableHsymm R m)

/-- An elementary symmetric function in the graded ring. -/
def elementarySymm (m : ℕ) : SymmetricFunction R :=
  DirectSum.of _ m (stableEsymm R m)

/-- Reverse the hook expansion so that the summation index is the size of
the elementary block, as in the paper. -/
theorem hookSchur_eq_sum (p q : ℕ) :
    hookSchur R p q =
      ∑ k : Fin (q + 1), (-1 : SymmetricFunction R) ^ (q - k.val) *
        (completeSymm R (p + q + 1 - k.val) * elementarySymm R k.val) := by
  rw [hookSchur, of_stableSchur_shapePartition_hookDiagram_eq_sum,
    ← Finset.sum_range_reflect]
  rw [Fin.sum_univ_eq_sum_range (fun k => (-1 : SymmetricFunction R) ^ (q - k) *
    (completeSymm R (p + q + 1 - k) * elementarySymm R k))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.mem_range.mp hk
  rw [Nat.add_sub_cancel, show q - (q - k) = k by omega,
    show p + 1 + (q - k) = p + q + 1 - k by omega]
  rfl

/-- Tau Ceti's Giambelli theorem for a partition of a specified size. -/
theorem schur_eq_det {n : ℕ} (μ : Nat.Partition n) :
    (DirectSum.of _ n (stableSchur R μ) : SymmetricFunction R) =
      (Matrix.of fun i j : Fin (ofPartition μ).durfeeSize =>
        hookSchur R ((ofPartition μ).armLength (i, i)) ((ofPartition μ).legLength (j, j))).det := by
  have hc := of_stableSchur_toPartition (R := R) (ofPartition μ) (card_ofPartition μ)
  rw [toPartition_ofPartition] at hc
  exact hc.trans (of_stableSchur_shapePartition_eq_det_hookDiagram R (ofPartition μ))

/-- Equation (3.2), with the insertion signs of `plans` and the independent
choices and alternating signs of the hook expansions. -/
theorem schur_eq_plans {n : ℕ} (μ : Nat.Partition n) :
    (DirectSum.of _ n (stableSchur R μ) : SymmetricFunction R) =
      ((plans (axis μ)).map fun p =>
        (-1 : SymmetricFunction R) ^ p.1 *
          ∑ k : Choice p.2, (hookSign p.2 k : SymmetricFunction R) *
            ∏ i : Block p.2, if i.2 then
              DirectSum.of _ (margin p.2 k i) (stableEsymm R (margin p.2 k i))
            else DirectSum.of _ (margin p.2 k i) (stableHsymm R (margin p.2 k i))).sum := by
  rw [schur_eq_det]
  refine (det_eq_plans (hookSchur R)
    (fun i : Fin (ofPartition μ).durfeeSize => (ofPartition μ).armLength (i, i))
    (fun j => (ofPartition μ).legLength (j, j))).trans ?_
  rw [axis_ofFn]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact congrArg (_ * ·) (prod_hooks_eq_choices (hookSchur R) (completeSymm R) (elementarySymm R)
    (hookSchur_eq_sum R) p.2)

end HookLean.Young
