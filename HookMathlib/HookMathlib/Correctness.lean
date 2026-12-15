import HookLean.AllHooks
import HookLean.TreeWork
import HookMathlib.ListAssignments

/-!
# Proposition 3.1 and the correctness assertions of Theorem 1.1

The left hand side of the array identity is a dimension of intertwining maps
between actual complex Specht modules. It is independent of all the signed
counts. The two algorithms for a single triple, and the shared computation of
all hooks, agree with this dimension. The cost statements for the balanced
products use the explicit price hypothesis from `HookLean.TreeWork`.
-/

noncomputable section
namespace HookLean.Young
open Paired

variable {n : ℕ}

/-- **Proposition 3.1**. The signed array formula, including the degree-zero case. -/
theorem signed_array_formula (μ ν ξ : Nat.Partition n) :
    (kronecker μ ν ξ : ℤ) = arraySum (axis μ) (axis ν) (axis ξ) n := by
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum, ← sum_expansion (size_axis μ) (size_axis ν) (size_axis ξ)]
  simp only [specht_expansion]

/-- **Theorem 1.1(i)**. The digit recurrence with signed additions and
subtractions computes the complex Specht tensor multiplicity. The plan
bijection reindexes the three permutations, then the assignment
bijection gives the signed array count of Proposition 3.1. -/
theorem signedFormula_correct (μ ν ξ : Nat.Partition n) (hn : n ≠ 0) :
    Paired.signedFormula (axis μ) (axis ν) (axis ξ) n = (kronecker μ ν ξ : ℤ) :=
  (sumPlans_permutations μ ν ξ (fun x y z => contribution x y z n)).trans
    (kronecker_permutation_carry μ ν ξ hn).symm

/-- **Theorem 1.1(i)**. The balanced products over the bounded carry boxes
give the same answer for every valid rank bound. -/
theorem matrix_correct (μ ν ξ : Nat.Partition n) (hn : n ≠ 0)
    {k : ℕ} (hk : 0 < k) (hμ : (YoungDiagram.ofPartition μ).durfeeSize ≤ k)
    (hν : (YoungDiagram.ofPartition ν).durfeeSize ≤ k)
    (hξ : (YoungDiagram.ofPartition ξ).durfeeSize ≤ k) :
    sumPlans (axis μ) (axis ν) (axis ξ) (fun a b c => StateBound.matrixTerm k hk a b c n) =
      (kronecker μ ν ξ : ℤ) := by
  rw [StateBound.matrix_sum_correct k hk _ _ _ (by rwa [length_axis]) (by rwa [length_axis])
    (by rwa [length_axis]) n hn (size_axis μ) (size_axis ν) (size_axis ξ)]
  exact signedFormula_correct μ ν ξ hn

/-- Correctness together with the charge for the internal matrix products.
The price hypothesis is used only for the inequality. -/
theorem balanced_and_bounded (μ ν ξ : Nat.Partition n) (hn : n ≠ 0)
    {k : ℕ} (hk : 0 < k) (hμ : (YoungDiagram.ofPartition μ).durfeeSize ≤ k)
    (hν : (YoungDiagram.ofPartition ν).durfeeSize ≤ k)
    (hξ : (YoungDiagram.ofPartition ξ).durfeeSize ≤ k)
    (price : ℕ → ℕ) (C : ℕ) (hp : TreeWork.Fast price C) :
    sumPlans (axis μ) (axis ν) (axis ξ) (fun a b c => (TreeWork.term price k hk a b c n).1) =
      (kronecker μ ν ξ : ℤ) ∧
    TreeWork.allWork price k hk (axis μ) (axis ν) (axis ξ) n ≤
      2 ^ (72*k + TreeWork.bits k*(39*k)) *
        TreeWork.scalarFactor C (8*k^3+3*k) (TreeWork.bits n) := by
  constructor
  · simp only [TreeWork.term_result]
    exact matrix_correct μ ν ξ hn hk hμ hν hξ
  · exact TreeWork.rank_work price C hp k hk _ _ _
      (by rwa [length_axis]) (by rwa [length_axis]) (by rwa [length_axis]) n

/-- **Theorem 1.1(ii)**. The shared prefix tree lists the coefficients of
all hooks of size `n` in increasing order of leg length. -/
theorem allHooks_correct (μ ν : Nat.Partition n) (hn : n ≠ 0) :
    Paired.allHooks (axis μ) (axis ν) n =
      List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ) := by
  rw [Paired.allHooks_correct _ _ n hn (size_axis μ) (size_axis ν)]
  apply List.ext_getElem
  · simp
  · intro t _ ht
    simp only [List.length_ofFn] at ht
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    simpa only [axis_hook] using signedFormula_correct μ ν (hookPartition n t ht) hn

end HookLean.Young
