import HookMathlib.RowDPSnapshot

/-!
# Two local recurrences for row DP

A finite convolution is equal to a recurrence using one predecessor
column vector. At the boundary of the table a cell changes nothing.
-/

noncomputable section
namespace HookLean.RowDP
open Hooks Polynomial
variable {d e n : ℕ}

private def feedback (p : Cell d e) : ℤ[X] := if opposite p then -X else 1
private def feedforward (p : Cell d e) : ℤ[X] := if opposite p then -1 else X

private theorem signedFactor_succ (p : Cell d e) (m : ℕ) :
    signedFactor p (m+1) = feedback p * signedFactor p m +
      if m = 0 then feedforward p else 0 := by
  cases m <;> by_cases hp : opposite p <;>
    simp [signedFactor, cellSign, factor, feedback, feedforward, hp, pow_succ]
  ring

private theorem transition_sum (p : Cell d e) (U : State e) (c : Sums e) (hc : c p.2 ≤ n) :
    transition n p U c =
      ∑ m ∈ Finset.range (c p.2 + 1), signedFactor p m * U (c - Pi.single p.2 m) := by
  have hr : (Finset.range (n+1)).filter (fun m => m ≤ c p.2) = Finset.range (c p.2+1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [transition, ← hr, Finset.sum_filter]
  rw [← Fin.sum_univ_eq_sum_range]

private theorem pred_zero (c : Sums e) : c - 0 = c := by
  funext j
  simp

theorem transition_zero (n : ℕ) (p : Cell d e) (U : State e) (c : Sums e) (hc : c p.2 = 0) :
    transition n p U c = U c := by
  rw [transition_sum p U c (hc.le.trans (Nat.zero_le n)), hc]
  simp [pred_zero]

private theorem pred_succ (c : Sums e) (j : Fin (2*e)) (m : ℕ) :
    c - Pi.single j (m+1) = c - Pi.single j 1 - Pi.single j m := by
  funext k
  simp only [Pi.sub_apply, Pi.single_apply]
  split <;> omega

private theorem transition_succ (p : Cell d e) (U : State e) (c : Sums e)
    (hc : c p.2 ≤ n) (hpos : 0 < c p.2) :
    transition n p U c = U c + feedforward p * U (c - Pi.single p.2 1) +
      feedback p * transition n p U (c - Pi.single p.2 1) := by
  have hprev : (c - Pi.single p.2 1 : Sums e) p.2 = c p.2 - 1 := by simp
  have hprev' : (c - Pi.single p.2 1 : Sums e) p.2 ≤ n := hprev.le.trans ((Nat.sub_le _ _).trans hc)
  rw [transition_sum _ _ _ hc, transition_sum _ _ _ hprev', hprev, Nat.sub_add_cancel hpos,
    Finset.sum_range_succ']
  have hstep (m : ℕ) : signedFactor p (m+1) * U (c - Pi.single p.2 (m+1)) =
      (feedback p * signedFactor p m + if m = 0 then feedforward p else 0) *
        U (c - Pi.single p.2 1 - Pi.single p.2 m) := by
    rw [pred_succ, signedFactor_succ]
  simp only [hstep, add_mul, mul_assoc, ite_mul, zero_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_range,
    ite_eq_left hpos, Pi.single_zero, pred_zero, signedFactor_zero, one_mul]
  rw [add_comm _ (U c), add_comm (feedback p * _), add_assoc]

/-- Opposite parity gives `V = U - x U - t x V`. Equal parity gives
`V = U + t x U + x V`. This is an identity of coefficients in `x`. -/
theorem transition_recurrence (p : Cell d e) (U : State e) (c : Sums e)
    (hc : c p.2 ≤ n) (hpos : 0 < c p.2) :
    transition n p U c = if opposite p
      then U c - U (c - Pi.single p.2 1) - X * transition n p U (c - Pi.single p.2 1)
      else U c + X * U (c - Pi.single p.2 1) + transition n p U (c - Pi.single p.2 1) := by
  rw [transition_succ _ _ _ hc hpos]
  by_cases hp : opposite p <;> simp [feedback, feedforward, hp, sub_eq_add_neg]

end HookLean.RowDP
