import HookMathlib.RowDPDivision
import HookLean.ClassBound

/-!
# Explicit arithmetic and magnitude bounds

For positive ranks, ten times the stated order bounds the number
of coefficient additions and subtractions. Twelve times `d e L`
magnitude bits accommodate even the intermediate result of a two-step
cell update, where `L` is the ceiling of `log₂ (n + 1)`.
-/

namespace HookLean.RowDP

open ClassBound
variable {d e n : ℕ}

theorem bits_eq_clog_succ (n : ℕ) : bits n = Nat.clog 2 (n+1) := by
  apply Nat.le_antisymm
  · exact bits_le_of_lt ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl)
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (lt_two_pow_bits n)

def operationBound (d e n : ℕ) : ℕ :=
  10 * d.factorial * e.factorial * d * e * (n+1)^(2*min d e+1)

theorem operationBound_swap (d e n : ℕ) : operationBound e d n = operationBound d e n := by
  unfold operationBound
  rw [min_comm]
  ring

theorem budget_le (hd : 0 < d) (he : 0 < e) (hle : e ≤ d) (n : ℕ) :
    budget d e n ≤ operationBound d e n := by
  let K := (n+1)^(2*e+1)
  have hn : n ≤ d.factorial * e.factorial * d * e * K := by
    apply (Nat.le_succ n).trans
    exact (Nat.le_pow (Nat.succ_pos (2*e))).trans (Nat.le_mul_of_pos_left _ (by positivity))
  rw [budget, pairBudget_eq, operationBound, min_eq_right hle]
  calc
    _ ≤ d.factorial * e.factorial * ((8*d*e+1) * K) +
          d.factorial * e.factorial * d * e * K := Nat.add_le_add_left hn _
    _ = d.factorial * e.factorial * ((9*d*e+1) * K) := by ring
    _ ≤ d.factorial * e.factorial * ((10*d*e) * K) := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_right
      have hde : 1 ≤ d*e := Nat.mul_pos hd he
      rw [Nat.mul_assoc, Nat.mul_assoc]
      omega
    _ = _ := by unfold K; ring

theorem bound_swap (d e n : ℕ) : bound e d n = bound d e n := by
  unfold bound pairBound
  rw [show 4*e*d = 4*d*e by ring, Nat.mul_comm e.factorial]

private theorem factorial_le (h : d ≤ n) : d.factorial ≤ 2 ^ (bits n * d) := by
  rw [Nat.pow_mul]
  exact (Nat.factorial_le_pow d).trans
    (Nat.pow_le_pow_left (h.trans (lt_two_pow_bits n).le) _)

theorem bound_lt_pow (hd : 0 < d) (he : 0 < e) (hdn : d ≤ n) (hen : e ≤ n) :
    2 * bound d e n < 2 ^ (12*d*e * bits n) := by
  let L := bits n
  have hL : 0 < L := by
    simp only [L, bits, (hd.trans_le hdn).ne', ↓reduceIte]
    exact Nat.succ_pos _
  have hpow : (n+1)^(4*d*e) ≤ 2 ^ (L * (4*d*e)) := by
    rw [Nat.pow_mul 2]
    exact Nat.pow_le_pow_left (lt_two_pow_bits n) _
  have hfac := Nat.mul_le_mul (factorial_le hdn) (factorial_le hen)
  calc
    _ ≤ 2 * ((2^(L*d) * 2^(L*e)) * (2^(L*(4*d*e)) * 2^(4*d*e))) :=
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul hfac (Nat.mul_le_mul_right _ hpow))
    _ = 2 ^ (1 + ((L*d + L*e) + (L*(4*d*e) + 4*d*e))) := by
      rw [Nat.pow_add 2 1, Nat.pow_one, Nat.pow_add, Nat.pow_add 2 (L*d), Nat.pow_add 2 (L*_)]
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      have h1 : L*d ≤ L*(d*e) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ he)
      have h2 : L*e ≤ L*(d*e) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd)
      have h3 : d*e ≤ L*(d*e) := Nat.le_mul_of_pos_left _ hL
      have h4 : 0 < d*e := Nat.mul_pos hd he
      rw [show 12*d*e*bits n = 12*(L*(d*e)) by unfold L; ring,
        show 4*d*e = 4*(d*e) by ring, show L*(4*(d*e)) = 4*(L*(d*e)) by ring]
      omega

theorem peak_bits {m : ℕ} (hd : 0 < d) (he : 0 < e) (hdn : d ≤ n) (hen : e ≤ n)
    (h : m ≤ 2 * bound d e n) : bits m ≤ 12*d*e * Nat.clog 2 (n+1) := by
  rw [← bits_eq_clog_succ]
  exact bits_le_of_lt (h.trans_lt (bound_lt_pow hd he hdn hen))

end HookLean.RowDP
