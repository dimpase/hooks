import HookMathlib.AppendixLog
import Mathlib.Data.Nat.Choose.Central

/-!
# A square-root estimate for central binomial coefficients

The recurrence for the central binomial coefficients gives the required
logarithmic precision directly. Squaring first keeps the proof of the
two bounds entirely in the natural numbers.
-/

namespace HookLean.Appendix
open Nat

private theorem central_step (n : ℕ) :
    (n+1)^2 * (n+1).centralBinom^2 = (2*(2*n+1))^2 * n.centralBinom^2 := by
  rw [← mul_pow, succ_mul_centralBinom_succ, mul_pow]

theorem central_lower (n : ℕ) (hn : 0 < n) :
    16^n ≤ 4*n*n.centralBinom^2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (by positivity)
    calc
      _ = ((n+1)^2 * 16) * 16^n := by rw [pow_succ]; ring
      _ ≤ ((n+1)^2 * 16) * (4*n*n.centralBinom^2) := Nat.mul_le_mul_left _ ih
      _ = ((n+1)^2 * 16 * (4*n)) * n.centralBinom^2 := by ring
      _ ≤ (4*(n+1)*(2*(2*n+1))^2) * n.centralBinom^2 :=
        Nat.mul_le_mul_right _ (by linarith)
      _ = 4*(n+1) * ((n+1)^2 * (n+1).centralBinom^2) := by rw [central_step]; ring
      _ = _ := by ring

theorem central_upper (n : ℕ) :
    (n+1)*n.centralBinom^2 ≤ 16^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left (c := (n+1)^2) _ (by positivity)
    calc
      _ = (n+2) * ((n+1)^2 * (n+1).centralBinom^2) := by ring
      _ = ((n+2)*(2*(2*n+1))^2) * n.centralBinom^2 := by rw [central_step]; ring
      _ ≤ ((n+1)^2 * 16 * (n+1)) * n.centralBinom^2 :=
        Nat.mul_le_mul_right _ (by linarith)
      _ = ((n+1)^2 * 16) * ((n+1)*n.centralBinom^2) := by ring
      _ ≤ ((n+1)^2 * 16) * 16^n := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ]; ring

theorem L_central (n : ℕ) :
    L n.centralBinom = F (2*n) - 2*F n := by
  have h : n.centralBinom * n.factorial * n.factorial = (2*n).factorial := by
    rw [centralBinom_eq_two_mul_choose]
    simpa only [show 2*n-n = n by omega] using
      choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  have hL := congrArg L h
  rw [L_mul (mul_pos (centralBinom_pos n) (factorial_pos n)) (factorial_pos n),
    L_mul (centralBinom_pos n) (factorial_pos n)] at hL
  unfold F
  linarith

theorem L_four : L 4 = 2 * L 2 := by
  simpa using L_pow 2 2

theorem central_log (n : ℕ) (hn : 0 < n) :
    |F (2*n) - 2*F n - (2*(n:ℝ)*L 2 - L n/2)| ≤ 1 := by
  have hl := L_mono (central_lower n hn)
  have hu := L_mono ((Nat.mul_le_mul_right (n.centralBinom^2) (Nat.le_succ n)).trans
    (central_upper n))
  have hb := pow_pos (centralBinom_pos n) 2
  have h16 : L 16 = 4 * L 2 := by
    convert L_pow 2 4 using 1
  rw [L_mul (mul_pos (by decide : 0 < 4) hn) hb, L_mul (by decide) hn,
    L_pow, L_pow, L_four, h16, L_central] at hl
  rw [L_mul hn hb, L_pow, L_pow, h16, L_central] at hu
  norm_num only [Nat.cast_ofNat] at hl hu
  rw [abs_le]
  constructor <;> linarith [L_two.2]

theorem four_log (n : ℕ) (hn : 0 < n) :
    |F (4*n) - 4*F n - (4*(n:ℝ)*L 4 - 3/2*L n)| ≤ 4 := by
  have h₁ := abs_le.mp (central_log n hn)
  have h₂ := abs_le.mp (central_log (2*n) (by omega))
  rw [show 2*(2*n) = 4*n by omega, L_mul (by decide) hn, Nat.cast_mul, Nat.cast_ofNat] at h₂
  rw [L_four, abs_le]
  constructor <;> linarith [L_two]

end HookLean.Appendix
