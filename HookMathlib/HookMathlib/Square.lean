import HookMathlib.SquareFinite
import HookMathlib.SquareQuartic

/-!
# The two central series for rank-two flows, Section 9.2

The geometric factors give the same recurrence as the candidate
quartics. The initial checks below use kernel reduction on the finite
numerators. Injectivity of the cleared recurrence gives the counts in
every degree.
-/

namespace HookLean.Young

namespace Square

private theorem check_zero :
    (List.range 21).map (fun j => 6 * finitePart 0 j) =
      (List.range 21).map (clear zeroSix) := by decide +kernel

private theorem check_unit :
    (List.range 21).map (fun j => 6 * finitePart 1 j) =
      (List.range 21).map (clear unitSix) := by decide +kernel

private theorem sequence_eq {h : ℤ} (h0 : 0 ≤ h) (h1 : h ≤ 1) (F : Seq)
    (hcheck : (List.range 21).map (fun j => 6 * finitePart h j) =
      (List.range 21).map (clear F))
    (hevent : ∀ j, 20 < j → clear F j = 0) :
    (fun j => 6 * count (grade h) j) = F := by
  apply clear_injective
  rw [clear_scale]
  funext j
  by_cases hj : j < 21
  · rw [finitePart_eq h0 h1]
    exact List.map_inj_left.mp hcheck j (List.mem_range.mpr hj)
  · have h' : 20 < j := by omega
    rw [numerator_zero h0 h1 j h', hevent j h', mul_zero]

theorem zero_sequence (j : ℕ) : 6 * count (grade 0) j = zeroSix j := by
  apply congrFun (sequence_eq (h := 0) le_rfl (by decide) zeroSix check_zero _) j
  intro k hk
  simpa only [Nat.sub_add_cancel (show 12 ≤ k by omega)] using clear_zeroSix (k-12)

theorem unit_sequence (j : ℕ) : 6 * count (grade 1) j = unitSix j := by
  apply congrFun (sequence_eq (h := 1) (by decide) le_rfl unitSix check_unit _) j
  intro k hk
  simpa only [Nat.sub_add_cancel (show 15 ≤ k by omega)] using clear_unitSix (k-15)

end Square

open Square

@[simp] theorem squareDelta_zero : squareDelta 0 = 0 := by
  funext p
  simp [squareDelta]

/-- The coefficient of the zero divergence vector is the quartic `Q`. -/
theorem zero_flow_card (j : ℕ) : Nat.card (Flow 2 j 0) = Extremal.Q j := by
  have h := zero_sequence j
  rw [zeroSix_eq, ← card_flow, squareDelta_zero] at h
  omega

/-- The other central divergence vector, including degrees zero, one and two. -/
theorem unit_flow_card (j : ℕ) :
    6 * (Nat.card (Flow 2 j (squareDelta 1)) : ℤ) = unitSix j := by
  rw [card_flow, unit_sequence]

theorem unit_flow_difference (j : ℕ) (hj : 3 ≤ j) :
    6 * ((Extremal.Q j : ℤ) - Nat.card (Flow 2 j (squareDelta 1))) =
      18*(j : ℤ)^2 - 66*(j : ℤ) + 90 + Extremal.correction j := by
  rw [mul_sub, unit_flow_card, ← zeroSix_eq, difference j hj]

/-- Strict comparison between the odd central weight and the even one. -/
theorem unit_flow_lt (j : ℕ) : Nat.card (Flow 2 j (squareDelta 1)) < Extremal.Q j := by
  have h := unitSix_lt j
  rw [← unit_flow_card, zeroSix_eq] at h
  omega

end HookLean.Young
