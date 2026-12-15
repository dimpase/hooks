import HookLean.OutputBound
import HookMathlib.Correctness
import HookMathlib.ExpansionMatrix

/-!
# The stored implementations compute the Specht multiplicities

Both programs build finite arrays of integers using packed addresses.
The single-coefficient theorem includes the width of the final count.
The hook theorem bounds the total number of bits needed to write the list.
-/

namespace HookLean.Young
open OutputBound
variable {n k : ℕ}

theorem stored_single (μ ν ξ : Nat.Partition n) (hn : n ≠ 0) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) (hf : rank ξ ≤ k) :
    Dense.signedFormula k (axis μ) (axis ν) (axis ξ) n = (kronecker μ ν ξ : ℤ) := by
  rw [Dense.signedFormula_correct k hk _ _ _ (by rwa [length_axis]) (by rwa [length_axis])
    (by rwa [length_axis]), signedFormula_correct μ ν ξ hn]

theorem stored_hooks (μ ν : Nat.Partition n) (hn : n ≠ 0) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) :
    Dense.allHooks k (axis μ) (axis ν) n =
      List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ) := by
  rw [Dense.allHooks_correct k hk _ _ (by rwa [length_axis]) (by rwa [length_axis]),
    allHooks_correct μ ν hn]

theorem kronecker_bits (μ ν ξ : Nat.Partition n) (hn : n ≠ 0) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) (hf : rank ξ ≤ k) :
    TreeWork.bits (kronecker μ ν ξ) + 1 ≤ width k n := by
  have h := signedFormula_width hk (axis μ) (axis ν) (axis ξ)
    (by rwa [length_axis]) (by rwa [length_axis]) (by rwa [length_axis]) n
  rw [stored_single μ ν ξ hn hk hd he hf] at h
  exact h

theorem hook_list_bits (μ ν : Nat.Partition n) (hn : n ≠ 0) (hk : 0 < k)
    (hd : rank μ ≤ k) (he : rank ν ≤ k) :
    outputSize (List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ)) ≤
      n * width k n := by
  rw [← stored_hooks μ ν hn hk hd he]
  exact output_width hk _ _ (by rwa [length_axis]) (by rwa [length_axis]) n hn
    (size_axis μ) (size_axis ν)

end HookLean.Young
