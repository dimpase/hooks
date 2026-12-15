import HookMathlib.SquareSeries
import HookLean.Extremal

/-!
# Quartics for the two series

Scale both candidate sequences by six to work entirely with integers.
Four successive differences of step two, followed by one of step four,
annihilate every quartic and every period-four sequence. After the first
three degrees this applies to both candidates.
-/

namespace HookLean.Young.Square
open Extremal

def zeroSix (j : ℕ) : ℤ :=
  (j : ℤ)^4 + 2*(j : ℤ)^3 - 4*(j : ℤ)^2 + 19*(j : ℤ) + correction j

def unitSix (j : ℕ) : ℤ :=
  if j < 3 then (if j = 0 then 0 else if j = 1 then 6 else 30)
  else (j : ℤ)^4 + 2*(j : ℤ)^3 - 22*(j : ℤ)^2 + 85*(j : ℤ) - 90

theorem zeroSix_eq (j : ℕ) : zeroSix j = 6 * (Q j : ℤ) := by
  have h := congrArg (Nat.cast : ℕ → ℤ) (Q_exact j)
  push_cast at h
  unfold zeroSix
  omega

theorem difference (j : ℕ) (hj : 3 ≤ j) :
    zeroSix j - unitSix j = 18*(j : ℤ)^2 - 66*(j : ℤ) + 90 + correction j := by
  rw [zeroSix, unitSix, ite_eq_right (not_lt.mpr hj)]
  ring

theorem unitSix_lt (j : ℕ) : unitSix j < zeroSix j := by
  by_cases hj : 3 ≤ j
  · apply sub_pos.mp
    rw [difference j hj,
      show 18*(j : ℤ)^2 - 66*(j : ℤ) + 90 = 18*((j : ℤ)-2)^2 + 6*((j : ℤ)-2) + 30 by ring]
    have := sq_nonneg ((j : ℤ)-2)
    omega
  · have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases h with rfl | rfl | rfl <;> decide

private theorem period (j : ℕ) : correction (j+4) = correction j := by
  unfold correction
  rw [show (j+4)*(j+4+1) = j*(j+1) + 8*j + 20 by ring]
  split <;> split <;> omega

private theorem clear_step (F : Seq) (m : ℕ) :
    clear F (m+12) = (F (m+12) - F (m+8)) - 4*(F (m+10)-F (m+6)) +
      6*(F (m+8)-F (m+4)) - 4*(F (m+6)-F (m+2)) + (F (m+4)-F m) := by
  simp +arith [clear, diff, shift]

theorem clear_zeroSix (m : ℕ) : clear zeroSix (m+12) = 0 := by
  have h12 : correction (m+12) = correction (m+8) := period (m+8)
  have h10 : correction (m+10) = correction (m+6) := period (m+6)
  have h8 : correction (m+8) = correction (m+4) := period (m+4)
  have h6 : correction (m+6) = correction (m+2) := period (m+2)
  rw [clear_step]
  simp only [zeroSix, h12, h10, h8, h6, period m]
  push_cast
  ring

theorem clear_unitSix (m : ℕ) : clear unitSix (m+15) = 0 := by
  rw [show m+15 = m+3+12 by omega, clear_step]
  have h (k : ℕ) : ¬m+3+k < 3 := by omega
  simp only [unitSix, ite_eq_right (h _), ite_eq_right (show ¬m+3 < 3 by omega)]
  push_cast
  ring

end HookLean.Young.Square
