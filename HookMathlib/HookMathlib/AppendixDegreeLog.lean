import HookMathlib.AppendixDimension
import HookMathlib.AppendixLog

/-!
# Logarithms of Specht dimensions and their ratios
-/

namespace HookLean.Appendix
open Filter Real YoungDiagram

variable {n v w : ℕ}

theorem L_degree (ρ : Nat.Partition n) :
    L (degree ρ) + L (hooks (ofPartition ρ)) = F n := by
  have h : 0 < degree ρ * hooks (ofPartition ρ) := by
    rw [degree_mul_hooks]
    exact Nat.factorial_pos _
  rw [← L_mul (degree_pos ρ) (Nat.pos_of_mul_pos_left h), degree_mul_hooks]
  rfl

theorem L_degree_bounds (ρ : Nat.Partition n) :
    0 ≤ L (degree ρ) ∧ L (degree ρ) ≤ F n :=
  ⟨L_nonneg _, L_mono (degree_le ρ)⟩

theorem log_ratio (ρ : Nat.Partition n) (μ : Nat.Partition v) (ν : Nat.Partition w) :
    log (ratio ρ μ ν) = L (degree ρ) - L (degree μ) - L (degree ν) := by
  have hp (k : ℕ) (τ : Nat.Partition k) : (degree τ : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (degree_pos τ))
  rw [ratio, log_div (hp _ ρ) (mul_ne_zero (hp _ μ) (hp _ ν)),
    log_mul (hp _ μ) (hp _ ν), ← sub_sub]
  rfl

theorem exp_bound {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (h : log x - log y ≤ c) :
    x ≤ exp c * y := by
  have he := exp_le_exp.mpr (sub_le_iff_le_add.mp h)
  rwa [exp_add, exp_log hx, exp_log hy] at he

theorem theta_of_log_bound {f g : ℕ → ℝ} {K : ℝ}
    (h : ∀ n, 0 < n → 0 < f n ∧ 0 < g n ∧ |log (f n) - log (g n)| ≤ K) :
    Asymptotics.IsTheta atTop f g := by
  constructor <;> apply Asymptotics.IsBigO.of_bound (exp K) <;>
    filter_upwards [eventually_ge_atTop 1] with n hn <;>
    obtain ⟨hf,hg,hu⟩ := h n hn <;>
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hf, abs_of_pos hg]
  · exact exp_bound hf hg (abs_le.mp hu).2
  · exact exp_bound hg hf (by linarith [(abs_le.mp hu).1])

end HookLean.Appendix
