import HookLean.BinaryLimits
import HookMathlib.BinaryAlgorithm
import HookMathlib.OutputOptimal
import HookMathlib.RowDPSize
import HookMathlib.TwoRow

/-!
# Input and output lengths in Theorem 1.1 and Corollary 1.5

The output lower bound counts ordinary binary digits, before adding
any separators or charges for storing the outputs. The upper bound
covers computation from the original unpadded coordinates.
-/

noncomputable section
namespace HookLean.Young
open TreeWork

variable {n k : ℕ} {x y : Packed.Bits.Axis} {μ ν : n.Partition}

/-- The paper's length parameter, with the same convention for all
positive arguments, including k = 1 and n = 1. -/
theorem bits_eq_clog (hn : 0 < n) : bits n = Nat.clog 2 (n+1) := by
  rw [← RowDP.bits_eq_clog_succ, ClassBound.bits, ite_eq_right hn.ne']
  rfl

theorem input_size (hn : 0 < n) (hμ : rank μ ≤ k) (hx : Input.Represents x (axis μ)) :
    Nat.clog 2 (n+1) ≤ Binary.inputSize x ∧
      Binary.inputSize x ≤ 4*k*Nat.clog 2 (n+1) := by
  rw [← bits_eq_clog hn]
  exact ⟨Binary.input_ge hx (size_axis μ) hn, (Binary.input_le hx (size_axis μ).le).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by rwa [length_axis])))⟩

/-- A rank-two instance whose single output loses at most three bits
relative to the binary size of the partition. -/
theorem binary_single_lower (hn : 6 ≤ n) :
    ∃ μ : n.Partition, rank μ = 2 ∧ ∀ x, Input.Represents x (axis μ) →
      let v := Binary.single x x x
      v.1 = Binary.digits (n/6+1) ∧ bits n ≤ v.1.length + 3 ∧ v.1.length ≤ bits n := by
  obtain ⟨ρ,hr,hg,hl,hu⟩ := TwoRow.output_bits n hn
  refine ⟨ρ,hr,fun x hx => ?_⟩
  dsimp only
  rw [binary_single (by omega) hx hx hx, Binary.digits_length]
  simp only [ClassBound.bits, ite_eq_right (by omega : n ≠ 0),
    ite_eq_right (by omega : kronecker ρ ρ ρ ≠ 0)] at hl hu
  exact ⟨congrArg Binary.digits hg, hl, hu⟩

theorem hook_digits (μ ν : n.Partition) :
    answerDigits μ ν ≤ Binary.outputSize ((hookAnswers μ ν).map Binary.digits) := by
  simp only [answerDigits, Binary.outputSize, hookAnswers, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_le_sum fun i _ => Binary.magnitude_le _

/-- **Corollary 1.5**, with lower and upper estimates on the actual
tapes returned by the same uniform program. The lower bound counts
only digits and thus applies also to any other separate binary output. -/
theorem binary_list_optimal (hk : 2 ≤ k) :
    ∃ C : ℕ, ∀ n : ℕ, 28 ≤ n →
      let L := Nat.clog 2 (n+1)
      (∃ μ : n.Partition, rank μ = 2 ∧ ∀ x, Input.Represents x (axis μ) →
        n*L ≤ 8 * Binary.outputSize (Binary.hooks x x).1) ∧
      (∀ μ ν : n.Partition, rank μ ≤ k → rank ν ≤ k →
        ∀ x y, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          let v := Binary.hooks x y
          v.1 = (hookAnswers μ ν).map Binary.digits ∧
          v.1.length = n ∧ Binary.outputSize v.1 ≤ v.2 ∧ v.2 ≤ C*n*L) := by
  obtain ⟨A,hA⟩ := binary_algorithm 0
  refine ⟨2^(A*(k*bits k)),fun n hn => ?_⟩
  have hp : 0 < n := by omega
  dsimp only
  rw [← bits_eq_clog hp]
  constructor
  · obtain ⟨μ,hr,hd⟩ := output_lower hn
    refine ⟨μ,hr,fun x hx => ?_⟩
    rw [binary_hooks hp hx hx]
    have hl := Nat.mul_le_mul_right (bits n) (show n ≤ 8*(n/6) by omega)
    rw [Nat.mul_assoc] at hl
    exact hl.trans (Nat.mul_le_mul_left _ (hd.trans (hook_digits μ μ)))
  · intro μ ν hμ hν x y hx hy
    obtain ⟨he,hc⟩ := (hA k n (by omega) hp).2.2 μ ν hμ hν x y hx hy
    exact ⟨he, by rw [he, List.length_map, hookAnswers, List.length_ofFn],
      Binary.output_le x y, hc⟩

end HookLean.Young
