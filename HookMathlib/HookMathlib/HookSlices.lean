import HookMathlib.ExpansionMatrix
import HookMathlib.MatrixPolynomial

/-!
# The two layers of a hook

The layer of size `k` with sign character has characteristic `h_(n-k) e_k`
together with the complementary trivial layer. Pieri gives the consecutive
hooks of legs `k` and `k-1`, with a single hook at either endpoint.
-/

noncomputable section
namespace HookLean.Young
open TauCeti TauCeti.SymmetricFunction YoungDiagram

variable {n : ℕ}

theorem hookPartition_zero (m : ℕ) :
    hookPartition (m+1) 0 (by omega) = Nat.Partition.indiscrete (m+1) := by
  apply ofPartition_injective
  rw [hookPartition, ofPartition_toPartition, ofPartition_indiscrete_succ]
  simp

theorem hookPartition_last (m : ℕ) :
    hookPartition (m+1) m (by omega) = Nat.Partition.ones (m+1) := by
  apply ofPartition_injective
  rw [hookPartition, ofPartition_toPartition, ofPartition_ones_succ]
  simp

/-- Degree-`n` Schur functions of hooks, extended by zero past the last hook. -/
def hookSymm (R : Type*) [CommRing R] (n k : ℕ) : SymmetricFunction R :=
  if h : k < n then DirectSum.of _ n (stableSchur R (hookPartition n k h)) else 0

variable (R : Type*) [CommRing R]

theorem hookSymm_eq {k : ℕ} (h : k < n) :
    hookSymm R n k = hookSchur R (n - 1 - k) k := by
  rw [hookSymm, dite_eq_left h, hookPartition, of_stableSchur_toPartition]
  rfl

theorem hookSymm_zero (hn : 0 < n) : hookSymm R n 0 = completeSymm R n := by
  obtain _ | m := n
  · omega
  rw [hookSymm, dite_eq_left hn, hookPartition_zero, stableSchur_indiscrete]
  rfl

theorem hookSymm_step {k : ℕ} (hk : k < n) :
    completeSymm R (n - (k+1)) * elementarySymm R (k+1) =
      hookSymm R n (k+1) + hookSymm R n k := by
  by_cases ht : k+1 < n
  · rw [hookSymm_eq R ht, hookSymm_eq R hk,
      show n - 1 - k = n - 1 - (k+1) + 1 by omega,
      show n - (k+1) = n - 1 - (k+1) + 1 by omega]
    exact of_stableHsymm_mul_of_stableEsymm R _ _
  · obtain rfl : n = k+1 := by omega
    rw [Nat.sub_self]
    simp only [hookSymm, lt_self_iff_false, ↓reduceDIte, hk, hookPartition_last, stableSchur_ones,
      completeSymm, stableHsymm_zero, of_stableSymmetricOne, one_mul, zero_add]
    rfl

end HookLean.Young

namespace HookLean.Hooks
open Polynomial

/-- Multiplication by `1 + X` adds each hook to its successor. The last
value of `F` is also checked, which controls the top degree. -/
theorem series_shift {n : ℕ} (F G : ℕ → ℤ) (h0 : F 0 = G 0)
    (hstep : ∀ k < n, F (k+1) = G (k+1) + G k) (hend : G n = 0) :
    (1 + X) * series n G = series (n+1) F := by
  have hadd : series (n+1) G = series n G := by
    simp [series, Finset.sum_range_succ, hend]
  rw [add_mul, one_mul, ← hadd]
  conv_lhs => rhs; rw [hadd]
  unfold series
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun k => C (F k) * X ^ k),
    h0, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [hstep k (Finset.mem_range.mp hk), map_add, add_mul, pow_succ]
  ac_rfl

end HookLean.Hooks
