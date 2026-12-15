import HookLean.MachineMultiply
import HookMathlib.BinaryOptimal

/-!
# Theorem 1.1 with a scalar machine hypothesis

Only the fast bound needs an assumption about fast multiplication.
The hypothesis is stated entirely in terms of ordinary natural numbers
and a fixed, finite-control deterministic machine on binary tapes.
The carry algorithm charges sequential table scans and uses indexed
access on local working arrays.
-/

noncomputable section
namespace HookLean.Young
open BitMachine TreeWork

variable {n : ℕ} {x y z : Packed.Bits.Axis} {μ ν ξ : Nat.Partition n}

/-- An unsigned machine with any proved time bound suffices for correct
balanced products. No signed arithmetic convention is imposed on it. -/
theorem binary_machine_correct {M : Machine} {T : ℕ → ℕ} (h : M.Multiplies T)
    (hn : 0 < n) (hx : Input.Represents x (axis μ)) (hy : Input.Represents y (axis ν))
    (hz : Input.Represents z (axis ξ)) :
    (Binary.fast (BinaryWord.lowHalf (M.unsigned T)) x y z).1 =
      Binary.digits (kronecker μ ν ξ) := binary_fast h.contract hn hx hy hz

/-- **Theorem 1.1** with the paper's lengths and a running-time hypothesis
on unsigned multiplication. All represented inputs are admitted. Neither
the direct algorithm nor the hook list uses the machine. -/
theorem binary_machine_algorithm (M : Machine) (C : ℕ) :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      let L := Nat.clog 2 (n+1)
      let K := 2^(A*(k*Nat.clog 2 (k+1)))
      (∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        ∀ x y z, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          Input.Represents z (axis ξ) →
        let answer := Binary.digits (kronecker μ ν ξ)
        let v := Binary.single x y z
        v.1 = answer ∧ v.2 ≤ K*L^2 ∧
          (M.Fast C →
            let w := Binary.fast (M.product C) x y z
            w.1 = answer ∧ w.2 ≤ K*L*(Nat.clog 2 (L+1))^2)) ∧
      (∀ μ ν : Nat.Partition n, rank μ ≤ k → rank ν ≤ k →
        ∀ x y, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          let v := Binary.hooks x y
          v.1 = (hookAnswers μ ν).map Binary.digits ∧ v.2 ≤ K*n*L) := by
  obtain ⟨A,hA⟩ := binary_algorithm (M.rate C + 4)
  refine ⟨A, fun k n hk hn => ?_⟩
  dsimp only
  rw [← bits_eq_clog hk, ← bits_eq_clog hn, ← bits_eq_clog (show 0 < bits n from Nat.succ_pos _)]
  obtain ⟨hd,hf,hl⟩ := hA k n hk hn
  refine ⟨?_,hl⟩
  intro μ ν ξ hμ hν hξ x y z hx hy hz
  obtain ⟨he,hc⟩ := hd μ ν ξ hμ hν hξ x y z hx hy hz
  refine ⟨he,hc,fun hm => ?_⟩
  rw [Nat.mul_assoc _ (bits n) ((bits (bits n))^2)]
  exact hf _ hm.contract μ ν ξ hμ hν hξ x y z hx hy hz

end HookLean.Young
