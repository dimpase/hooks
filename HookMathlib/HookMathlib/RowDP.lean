import HookMathlib.RowDPSize
import HookMathlib.HookFormula

/-!
# Section 6.2: computation by rows

The executable algorithm takes two lists of Frobenius coordinates and
returns a function of the hook leg. Its arithmetic counters cover every
addition and subtraction on coefficients, including the final division.
The proof identifies the whole output with Specht multiplicities.
-/

namespace HookLean.RowDP

open Young Polynomial
variable {n : ℕ}

private theorem rank_le (μ : Nat.Partition n) : rank μ ≤ n := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (f := fun _ => 1) (g := fun i => (coordinates μ).arm i + (coordinates μ).leg i + 1)
    (fun _ _ => Nat.succ_pos _)
  simpa [sum_coordinates μ] using h

private theorem coeff_hooks (μ ν : Nat.Partition n) (a : ℕ) :
    (Hooks.series n (hookValue μ ν)).coeff a = hookValue μ ν a := by
  by_cases ha : a < n
  · exact Hooks.coeff_series _ ha
  · simp [Hooks.series, Finset.sum_ite_eq, ha, hookValue]

private theorem hooks_swap (μ ν : Nat.Partition n) : hookValue ν μ = hookValue μ ν := by
  funext a
  by_cases ha : a < n
  · simp [hookValue, ha, kronecker_swap ν μ]
  · simp [hookValue, ha]

private theorem calculate_hooks (μ ν : Nat.Partition n) (hn : 0 < n) :
    (calculate n (coordinates μ) (coordinates ν)).Verified (hookValue μ ν)
      (budget (rank μ) (rank ν) n) (2 * bound (rank μ) (rank ν) n) := by
  have h := calculate_verified n (coordinates μ) (coordinates ν) (Hooks.series n (hookValue μ ν))
    ((polynomial_eq_witnesses n (coordinates μ) (coordinates ν)).trans
      (exterior_identity μ ν hn).symm)
    (by intro i; rw [coeff_hooks, hookValue]; split <;> simp)
  have he : through (Hooks.series n (hookValue μ ν)).coeff n = hookValue μ ν := by
    funext i
    by_cases hi : i ≤ n
    · simp [through, hi, coeff_hooks]
    · simp [through, hi, hookValue, show ¬ i < n by omega]
  rwa [he] at h

theorem compute_verified (μ ν : Nat.Partition n) (hn : 0 < n) :
    (compute n (coordinates μ) (coordinates ν)).Verified (hookValue μ ν)
      (operationBound (rank μ) (rank ν) n) (2 * bound (rank μ) (rank ν) n) := by
  rw [compute]
  split
  · next h =>
    exact (calculate_hooks μ ν hn).relax (budget_le (rank_pos μ hn) (rank_pos ν hn) h n) le_rfl
  · next h =>
    have hv := (calculate_hooks ν μ hn).relax
      (budget_le (rank_pos ν hn) (rank_pos μ hn) (le_of_not_ge h) n) le_rfl
    rwa [hooks_swap μ ν, operationBound_swap, bound_swap] at hv

/-- **Proposition of Section 6.2.** The hook polynomial is computed at
all degrees with at most `10 d! e! d e (n+1)^(2 min(d,e)+1)` coefficient
additions and subtractions on integers with at most `12 d e L` magnitude
bits. The arithmetic model and its exclusions are in `RowDPCost`. -/
theorem proposition_rowdp (μ ν : Nat.Partition n) (hn : 0 < n) :
    let d := rank μ
    let e := rank ν
    let result := compute n (coordinates μ) (coordinates ν)
    result.value = hookValue μ ν ∧
    result.count ≤ 10 * d.factorial * e.factorial * d * e * (n+1)^(2 * min d e + 1) ∧
    ClassBound.bits result.peak ≤ 12*d*e * Nat.clog 2 (n+1) := by
  have h := compute_verified μ ν hn
  exact ⟨h.result, h.cost,
    peak_bits (rank_pos μ hn) (rank_pos ν hn) (rank_le μ) (rank_le ν) h.size⟩

theorem compute_hook (μ ν : Nat.Partition n) (a : ℕ) (ha : a < n) :
    (compute n (coordinates μ) (coordinates ν)).value a =
      (kronecker μ ν (hookPartition n a ha) : ℤ) := by
  rw [(compute_verified μ ν (by omega)).result, hookValue, dite_eq_left ha]

end HookLean.RowDP
