import HookMathlib.Algorithm
import HookMathlib.Quartic

/-!
# Optimal order for writing the hook list (Corollary 1.5)

For the lower bound we count only magnitude bits. Even a zero result
costs zero in that convention. The upper bound includes access, signs
and writing the complete output in the bit model of Theorem 1.1.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Extremal

variable {k n : ℕ}

def answerDigits (μ ν : n.Partition) : ℕ :=
  ∑ t : Fin n, ClassBound.bits (kronecker μ ν (hookPartition n t t.isLt))

theorem digits_eq (μ : n.Partition) :
    digits coefficient (ofPartition μ).rowLens = answerDigits μ μ := by
  have hr : List.range n = List.ofFn fun i : Fin n => i.val := by
    apply List.ext_getElem <;> simp
  rw [digits, sum_rowLens_eq_card, card_ofPartition, hr, List.map_ofFn, List.sum_ofFn, answerDigits]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, ← hook_rows i.isLt, coefficient_rows]

theorem answerDigits_le (μ ν : n.Partition) :
    answerDigits μ ν ≤ OutputBound.outputSize
      (List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ)) := by
  rw [OutputBound.outputSize, List.map_ofFn, List.sum_ofFn]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Function.comp_apply, Int.natAbs_natCast, ClassBound.bits, TreeWork.bits]
  split <;> omega

theorem output_lower (hn : 28 ≤ n) :
    ∃ μ : n.Partition, rank μ = 2 ∧ n / 6 * TreeWork.bits n ≤ answerDigits μ μ := by
  obtain ⟨l, ⟨A,B,C,D,h₁,h₂,rfl⟩, hs, hd⟩ := Extremal.output_lower equality_case hn
  let E := doubleEnds (doubleGaps A B C D)
  have he : E.diagram.rowLens = double A B C D := double_rows h₁ h₂ C D
  have hc : E.size = n := by rw [← E.card, ← sum_rowLens_eq_card, he, hs]
  refine ⟨E.shape hc,E.rank_shape hc,?_⟩
  rw [← digits_eq, Ends.of_shape, he]
  simpa only [ClassBound.bits, ite_eq_right (by omega : n ≠ 0), TreeWork.bits] using hd

/-- **Corollary 1.5**. The lower bound applies to any separate binary
encoding using at least the magnitude bits of each answer. The upper
bound is witnessed by the stored simultaneous algorithm. -/
theorem list_optimal (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ n : ℕ, 28 ≤ n →
      (∃ μ : n.Partition, rank μ ≤ k ∧ n * TreeWork.bits n ≤ 8 * answerDigits μ μ) ∧
      (∀ μ ν : n.Partition, rank μ ≤ k → rank ν ≤ k →
        let v := BitModel.hooks k (axis μ) (axis ν) n
        v.1 = List.ofFn (fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ)) ∧
        v.2 ≤ C * n * TreeWork.bits n) := by
  refine ⟨BitModel.listFactor k, fun n hn => ⟨?_,?_⟩⟩
  · obtain ⟨μ,hr,hd⟩ := output_lower hn
    refine ⟨μ,by omega,?_⟩
    have hl := Nat.mul_le_mul_right (TreeWork.bits n) (show n ≤ 8*(n/6) by omega)
    rw [Nat.mul_assoc] at hl
    exact hl.trans (Nat.mul_le_mul_left _ hd)
  · intro μ ν hμ hν
    exact ⟨list_answer μ ν (by omega) (by omega) hμ hν,
      BitModel.hooks_le k (by omega) _ _ (by rwa [length_axis]) (by rwa [length_axis]) n (by omega)⟩

end HookLean.Young
