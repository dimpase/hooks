import HookLean.RankFactor
import HookMathlib.Stored

/-!
# Theorem 1.1 in the binary cost model

All result types here refer to the dimension of a complex intertwiner
space. The operation prices are specified in `HookLean.BitModel`.
The multiplication bound is needed only for the fast time estimate.
-/

namespace HookLean.Young

open BitModel TreeWork
variable {n k : ℕ}

/-- Both implementations for one coefficient agree with its representation
theoretic definition. The equality holds for any multiplication price. -/
theorem single_answers (μ ν ξ : Nat.Partition n) (hn : 0 < n) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) (hf : rank ξ ≤ k) (mulPrice : ℕ → ℕ) :
    (single k (axis μ) (axis ν) (axis ξ) n).1 = (kronecker μ ν ξ : ℤ) ∧
    (fast mulPrice k hk (axis μ) (axis ν) (axis ξ) n).1 = (kronecker μ ν ξ : ℤ) := by
  rw [single_result, fast_result]
  exact ⟨stored_single μ ν ξ hn.ne' hk hd he hf, matrix_correct μ ν ξ hn.ne' hk hd he hf⟩

theorem list_answer (μ ν : Nat.Partition n) (hn : 0 < n) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) :
    (hooks k (axis μ) (axis ν) n).1 =
      List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ) := by
  rw [hooks_result, stored_hooks μ ν hn.ne' hk hd he]

/-- **Theorem 1.1**. There is one exponent constant for all positive
ranks and sizes. The three programs return their answers and the charges
in the bit model. The input consists of the binary Frobenius coordinates.
`bits n` is the input length parameter, and `treeLength n` is
`bits n * (bits (bits n))^2`. -/
theorem algorithm_theorem (C : ℕ) :
    ∃ A : ℕ, ∀ (k n : ℕ) (hk : 0 < k), 0 < n →
      let K := 2^(A*(k*bits k))
      (∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        let v := single k (axis μ) (axis ν) (axis ξ) n
        v.1 = (kronecker μ ν ξ : ℤ) ∧ v.2 ≤ K * (bits n)^2) ∧
      (∀ mulPrice : ℕ → ℕ, Fast mulPrice C →
        ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        let v := fast mulPrice k hk (axis μ) (axis ν) (axis ξ) n
        v.1 = (kronecker μ ν ξ : ℤ) ∧ v.2 ≤ K * treeLength n) ∧
      (∀ μ ν : Nat.Partition n, rank μ ≤ k → rank ν ≤ k →
        let v := hooks k (axis μ) (axis ν) n
        v.1 = (List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ)) ∧
        v.2 ≤ K * n * bits n) := by
  obtain ⟨A,hA⟩ := uniform_rank C
  refine ⟨A, fun k n hk hn => ?_⟩
  obtain ⟨hs,hl,hf⟩ := hA k hk
  have hlen (μ : Nat.Partition n) (h : rank μ ≤ k) : (axis μ).length ≤ k := by
    rwa [length_axis]
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν ξ hμ hν hξ
    exact ⟨(single_answers μ ν ξ hn hk hμ hν hξ (fun _ => 0)).1,
      (single_le k hk _ _ _ (hlen μ hμ) (hlen ν hν) (hlen ξ hξ) n).trans
        (Nat.mul_le_mul_right _ hs)⟩
  · intro price hp μ ν ξ hμ hν hξ
    exact ⟨(single_answers μ ν ξ hn hk hμ hν hξ price).2,
      (fast_le price C hp k hk _ _ _ (hlen μ hμ) (hlen ν hν) (hlen ξ hξ) n).trans
        (Nat.mul_le_mul_right _ hf)⟩
  · intro μ ν hμ hν
    exact ⟨list_answer μ ν hn hk hμ hν,
      (hooks_le k hk _ _ (hlen μ hμ) (hlen ν hν) n hn.ne').trans
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n hl))⟩

end HookLean.Young
