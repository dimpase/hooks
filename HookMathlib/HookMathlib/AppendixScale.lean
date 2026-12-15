import HookMathlib.AppendixCentral

/-!
# The enlargement scale of Appendix A.1

The estimates are uniform over the choice of the three original
partitions. The relevant comparison is between `m log(m+2)` and
`log T = m² log(m+2)`.
-/

namespace HookLean.Appendix

/-- The parameter `T` used for each of the two inner diagrams. -/
def scale (m : ℕ) : ℕ := (m+2)^(m^2)

/-- The size of the outer enlarged diagram. -/
def paddedN (m : ℕ) : ℕ := 4*scale m + m

theorem scale_square (m : ℕ) : m^2 < scale m :=
  Nat.lt_pow_self (show 1 < m+2 by omega)

theorem scale_two (m : ℕ) : 2*m < scale m := by
  match m with
  | 0 | 1 => decide
  | m+2 => exact lt_of_le_of_lt (by nlinarith) (scale_square _)

theorem scale_lt (m : ℕ) : m < scale m := by
  have := scale_two m
  omega

theorem scale_pos (m : ℕ) : 0 < scale m := (Nat.zero_le _).trans_lt (scale_lt m)

theorem scale_fourth (m : ℕ) (hm : 2 ≤ m) : (m+2)^4 ≤ scale m :=
  Nat.pow_le_pow_right (by omega : 0 < m+2) (Nat.pow_le_pow_left hm 2)

theorem scale_large (m : ℕ) (hm : 2 ≤ m) : 256 ≤ scale m :=
  (Nat.pow_le_pow_left (by omega : 4 ≤ m+2) 4).trans (scale_fourth m hm)

theorem L_scale (m : ℕ) : L (scale m) = (m:ℝ)^2 * L (m+2) := by
  rw [scale, L_pow, Nat.cast_pow]

theorem L_paddedN (m : ℕ) :
    L (scale m) ≤ L (paddedN m) ∧ L (paddedN m) ≤ L (scale m) + 5 := by
  have := scale_lt m
  unfold paddedN
  simpa only [Nat.cast_ofNat] using L_interval (scale_pos m) (a := 4*scale m + m)
    (by omega) (show 4*scale m+m ≤ 5*scale m by omega)

theorem L_paddedN_pos (m : ℕ) : 0 < L (paddedN m) := by
  have := scale_pos m
  have h := L_mono (show 2 ≤ paddedN m by unfold paddedN; omega)
  linarith [L_two.1]

theorem L_scale_small (m : ℕ) (hm : 2 ≤ m) : (m:ℝ)*L (scale m) ≤ scale m := by
  rw [L_scale, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (L_le (m+2)) (by positivity : 0 ≤ (m:ℝ)*m^2)).trans ?_
  have h : m*m^2*(m+2) ≤ (m+2)^4 := by nlinarith [Nat.zero_le (m^3)]
  exact_mod_cast h.trans (scale_fourth m hm)

theorem L_scale_bound {u m t : ℕ} (hm : 2 ≤ m) (hu : u ≤ m) (ht : t ≤ 2*scale m) :
    (u:ℝ)*L (2*t) ≤ 2*(scale m:ℝ) := by
  have hc : (u:ℝ) ≤ m := Nat.cast_le.mpr hu
  have hp := L_mono (show 2*t ≤ 4*scale m by omega)
  rw [L_mul (by decide) (scale_pos m), L_four] at hp
  have hle : 2*(m:ℝ) ≤ scale m := by exact_mod_cast (scale_two m).le
  refine (mul_le_mul hc hp (L_nonneg _) (by positivity)).trans ?_
  linarith only [hle, L_scale_small m hm,
    mul_le_mul_of_nonneg_left L_two.2 (Nat.cast_nonneg (α := ℝ) m)]

end HookLean.Appendix
