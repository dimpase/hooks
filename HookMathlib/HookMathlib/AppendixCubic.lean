import HookMathlib.AppendixCubicLog

/-!
# Cubic dimension ratio, Appendix A.2

We obtain explicit two-sided bounds for every positive parameter and
the asymptotic order of both individual dimensions and the ratio.
-/

noncomputable section
namespace HookLean.Appendix
open Filter Real

private theorem log_size (s n : ℕ) (hs : 0 < s) (hn : s^2 ≤ n) (hn' : n ≤ 14*s^2) :
    2*L s ≤ L n ∧ L n ≤ 2*L s + 14 := by
  simpa only [L_pow, Nat.cast_ofNat] using L_interval (pow_pos hs 2) hn hn'

private theorem degree_theta {deg N : ℕ → ℕ}
    (hd : ∀ s, 0 < s → 0 < deg s) (hn : ∀ s, 0 < s → s^2 ≤ N s ∧ N s ≤ 14*s^2)
    (h : ∀ s, 0 < s → |L (deg s) - ((N s:ℝ)*L 4 - 6*L s)| ≤ 160) :
    Asymptotics.IsTheta atTop (fun s => (deg s:ℝ))
      (fun s => (4:ℝ)^(N s)/(N s:ℝ)^3) := by
  apply theta_of_log_bound (K := 202)
  intro s hs
  obtain ⟨hl, hu⟩ := hn s hs
  have hn' := (pow_pos hs 2).trans_le hl
  refine ⟨Nat.cast_pos.mpr (hd s hs), by positivity, ?_⟩
  have hL := log_size s (N s) hs hl hu
  have he := abs_le.mp (h s hs)
  rw [log_div (by positivity) (by positivity), log_pow, log_pow, Nat.cast_ofNat, abs_le]
  unfold L at he hL
  rw [Nat.cast_ofNat] at he
  constructor <;> linarith only [hL, he]

theorem alpha_theta :
    Asymptotics.IsTheta atTop
      (fun s => ((if h : 0 < s then degree (cubicAlpha s h) else 0 : ℕ) : ℝ))
      (fun s => (4:ℝ)^(4*s^2+3*s)/((4*s^2+3*s:ℕ):ℝ)^3) := by
  apply degree_theta (N := fun s => 4*s^2+3*s)
  · intro s hs
    rw [dite_eq_left hs]
    exact degree_pos _
  · intro s hs
    have h : s ≤ s^2 := by nlinarith
    omega
  · intro s hs
    rw [dite_eq_left hs]
    exact alpha_log s hs

theorem gamma_theta :
    Asymptotics.IsTheta atTop
      (fun s => ((if h : 0 < s then degree (cubicGamma s h) else 0 : ℕ) : ℝ))
      (fun s => (4:ℝ)^(8*s^2+6*s)/((8*s^2+6*s:ℕ):ℝ)^3) := by
  apply degree_theta (N := fun s => 8*s^2+6*s)
  · intro s hs
    rw [dite_eq_left hs]
    exact degree_pos _
  · intro s hs
    have h : s ≤ s^2 := by nlinarith
    omega
  · intro s hs
    rw [dite_eq_left hs]
    exact gamma_log s hs

theorem cubic_log_ratio (s : ℕ) (hs : 0 < s) :
    |log (ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs)) -
      log (((8*s^2+6*s:ℕ):ℝ)^3)| ≤ 522 := by
  have h : s ≤ s^2 := by nlinarith
  have hL := log_size s (8*s^2+6*s) hs (by omega) (by omega)
  have ha := abs_le.mp (alpha_log s hs)
  have hg := abs_le.mp (gamma_log s hs)
  have hn : ((8*s^2+6*s:ℕ):ℝ) = 2 * ((4*s^2+3*s:ℕ):ℝ) := by
    exact_mod_cast show 8*s^2+6*s = 2*(4*s^2+3*s) by omega
  rw [hn] at hg
  rw [log_ratio, log_pow, Nat.cast_ofNat, abs_le]
  change -522 ≤ _ - 3*L (8*s^2+6*s) ∧ _ - 3*L (8*s^2+6*s) ≤ 522
  constructor <;> linarith only [hL, ha, hg]

theorem cubic_ratio_bounds (s : ℕ) (hs : 0 < s) :
    exp (-522) * ((8*s^2+6*s:ℕ):ℝ)^3 ≤
      ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) ∧
    ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) ≤
      exp 522 * ((8*s^2+6*s:ℕ):ℝ)^3 := by
  obtain ⟨hl,hu⟩ := abs_le.mp (cubic_log_ratio s hs)
  refine ⟨?_, exp_bound (ratio_pos ..) (by positivity) hu⟩
  have he := exp_le_exp.mpr (le_sub_iff_add_le.mp hl)
  rwa [exp_add, exp_log (by positivity), exp_log (ratio_pos ..)] at he

/-- The dimension ratio for the cubic family, extended by zero at zero. -/
def cubicRatio (s : ℕ) : ℝ :=
  if hs : 0 < s then ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) else 0

/-- The ratio has order `N³`, where `N` is the size of the outer diagram. -/
theorem cubic_theta :
    Asymptotics.IsTheta atTop cubicRatio (fun s => ((8*s^2+6*s:ℕ):ℝ)^3) := by
  apply theta_of_log_bound (K := 522)
  intro s hs
  rw [cubicRatio, dite_eq_left hs]
  exact ⟨ratio_pos .., by positivity, cubic_log_ratio s hs⟩

end HookLean.Appendix
