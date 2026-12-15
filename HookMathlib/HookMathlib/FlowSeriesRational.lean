import HookMathlib.FlowSeriesSquare

/-!
# Closed forms for the two central Laurent coefficients

The variable `X` is the grading variable. Inverses are formal power
series inverses over the rationals. All their arguments have constant
coefficient one. These formulas include the small degrees.
-/

noncomputable section
namespace HookLean.Young.FlowSeries
open PowerSeries

theorem denom_ne_zero : denom ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  simp [denom] at hc

private theorem combine (y z b c h : PowerSeries ℚ) (hy : y*b = 1) (hz : z*c = 1)
    (hh : 2*h = 1) :
    2*y^5*z * (4*b^5 - 8*b^4 + 3*b^3 + 5*b^2 - 7*h*b + h*y*c) =
      (8 - 16*y + 6*y^2 + 10*y^3 - 7*y^4) * z + y^6 := by
  calc
    _ = (8*(y*b)^5 - 16*y*(y*b)^4 + 6*y^2*(y*b)^3 + 10*y^3*(y*b)^2 -
        7*(2*h)*y^4*(y*b)) * z + y^6*(2*h)*(z*c) := by ring
    _ = _ := by rw [hy,hz,hh]; ring

/-- The partial fractions for the zero-weight series in Section 9.2. -/
theorem F_zero :
    F 0 = 4 * ((1-X)⁻¹)^5 - 8 * ((1-X)⁻¹)^4 + 3 * ((1-X)⁻¹)^3 +
      5 * ((1-X)⁻¹)^2 - 7 * C (1/2 : ℚ) * (1-X)⁻¹ +
      C (1/2 : ℚ) * (1-X) * (1+X^2)⁻¹ := by
  have hh : 2 * C (1/2 : ℚ) = 1 := by
    rw [← map_ofNat (C : ℚ →+* PowerSeries ℚ) 2, ← map_mul]
    norm_num
  have h := combine (1-X) (1+X^2) _ _ _
    (PowerSeries.mul_inv_cancel _ (by simp)) (PowerSeries.mul_inv_cancel _ (by simp)) hh
  have ht : (2 : PowerSeries ℚ) ≠ 0 := by
    intro he
    have he' := congrArg constantCoeff he
    rw [map_ofNat, map_zero] at he'
    norm_num at he'
  apply mul_left_cancel₀ (mul_ne_zero ht denom_ne_zero)
  rw [mul_assoc, numerator_zero]
  calc
    2 * numerator P₀ = (1+X)^5 * ((8 - 16*(1-X) + 6*(1-X)^2 + 10*(1-X)^3 - 7*(1-X)^4) *
        (1+X^2) + (1-X)^6) := by
      simp [numerator, P₀, Matrix.mulVec, dotProduct, pairWeights, Fin.sum_univ_three]
      ring
    _ = _ := by rw [← h, denom]; ring

/-- The rational form of the unit-weight series in Section 9.2. -/
theorem F_one :
    F 1 = X * (1+X) * (1-X+3*X^2-X^3+X^4-X^5) * ((1-X)⁻¹)^5 := by
  have h : (1-X : PowerSeries ℚ) * (1-X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  apply mul_left_cancel₀ denom_ne_zero
  rw [numerator_one]
  calc
    numerator P₁ = (1+X)^5 * (1+X^2) * (X*(1+X)*(1-X+3*X^2-X^3+X^4-X^5)) *
        ((1-X)*(1-X)⁻¹)^5 := by
      rw [h]
      simp [numerator, P₁, Matrix.mulVec, dotProduct, pairWeights, Fin.sum_univ_three]
      ring
    _ = _ := by rw [denom]; ring

/-- The sign in the period-four correction is the parity of a triangular number. -/
theorem correction_sign (j : ℕ) :
    (Extremal.correction j : ℤ) = 3 + 3*(-1 : ℤ)^(j*(j+1)/2) := by
  simp only [neg_one_pow_eq_ite, Nat.even_iff, Extremal.correction]
  split <;> norm_num

/-- The displayed quartic of Section 1, as an equality in the rationals. -/
theorem coeff_F_zero (j : ℕ) :
    coeff j (F 0) =
      ((j : ℚ)^4 + 2*(j : ℚ)^3 - 4*(j : ℚ)^2 + 19*(j : ℚ) +
        3 + 3*(-1 : ℚ)^(j*(j+1)/2)) / 6 := by
  rw [coeff_F, squareDelta_zero, extract_zero, Int.cast_natCast]
  have h := Square.zeroSix_eq j
  rw [Square.zeroSix, correction_sign] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h'
  linarith

/-- The central coefficient difference in degrees zero, one and two. -/
theorem coeff_difference_initial (j : ℕ) (hj : j < 3) :
    coeff j (F 0 - F 1) = 2^j := by
  rw [map_sub, coeff_F, coeff_F, squareDelta_zero, extract_zero, extract_phi]
  have hu := congrArg (Int.cast : ℤ → ℚ) (unit_flow_card j)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
    norm_num [Square.unitSix, Extremal.Q, Extremal.correction] at hu ⊢ <;>
    first | linarith | (rw [hu]; norm_num)

/-- The central coefficient difference in every subsequent degree. -/
theorem coeff_difference (j : ℕ) (hj : 3 ≤ j) :
    coeff j (F 0 - F 1) =
      (6*(j : ℚ)^2 - 22*(j : ℚ) + 31 + (-1 : ℚ)^(j*(j+1)/2)) / 2 := by
  rw [map_sub, coeff_F, coeff_F, squareDelta_zero, extract_zero, extract_phi]
  have h := unit_flow_difference j hj
  rw [correction_sign] at h
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at h' ⊢
  linarith

end HookLean.Young.FlowSeries
