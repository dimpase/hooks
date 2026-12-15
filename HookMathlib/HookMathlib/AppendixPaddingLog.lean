import HookMathlib.AppendixBoundary
import HookMathlib.AppendixCentral

/-!
# The padded dimension formula with explicit error

The bound `4u/T` quantifies the error in the first displayed estimate
of Appendix A.1. Replacing the first binomial by a power divided by
`u!` costs at most a further `u²/T` in the logarithm.
-/

namespace HookLean.Appendix
open Nat Real

theorem L_choose_add (v w : ℕ) : L ((v+w).choose w) = F (v+w) - F v - F w := by
  have h := congrArg L (add_choose_mul_factorial_mul_factorial v w)
  have hp := choose_pos (show w ≤ v+w by omega)
  rw [L_mul (mul_pos hp (factorial_pos v)) (factorial_pos w), L_mul hp (factorial_pos v)] at h
  unfold F
  linarith

theorem L_bare (T : ℕ) (hT : 0 < T) :
    L ((2*T-1).choose T) = L T.centralBinom - L 2 := by
  have hh : T.centralBinom = 2 * (2*T-1).choose T := by
    rw [centralBinom_eq_two_mul_choose, two_mul ((2*T-1).choose T)]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    have h := choose_symm (show t+1 ≤ 2*t+1 by omega)
    rw [show 2*t+1-(t+1) = t by omega] at h
    rw [show 2*t.succ-1 = 2*t+1 by omega, show 2*t.succ = (2*t+1).succ by omega,
      choose_succ_succ, h]
  rw [hh, L_mul (by decide) (choose_pos (by omega))]
  ring

variable {u : ℕ} (ρ : Nat.Partition u) (T : ℕ) (h : u < T) (h₂ : 2*u < T)

private theorem outer_gap (h₂ : 2*u < T) :
    2*((u:ℝ)/(T-u:ℕ)) ≤ 4*(u:ℝ)/T := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hd : 0 < ((T-u:ℕ):ℝ) := by exact_mod_cast (show 0 < T-u by omega)
  have hle : (T:ℝ) ≤ 2 * ((T-u:ℕ):ℝ) := by exact_mod_cast (show T ≤ 2*(T-u) by omega)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) u)]

/-- Equation (pad) with an explicit bound on the logarithmic error. -/
theorem padded_degree_formula (h₂ : 2*u < T) :
    ∃ δ : ℝ, |δ| ≤ 4*(u:ℝ)/T ∧
      (degree (padded ρ T h) : ℝ) =
        ((2*T+u).choose u : ℝ) * ((2*T-1).choose T : ℝ) * degree ρ * exp δ := by
  let δ := L (degree (padded ρ T h)) - L ((2*T+u).choose u) -
    L ((2*T-1).choose T) - L (degree ρ)
  refine ⟨δ, ?_, ?_⟩
  · unfold δ
    rw [L_choose_add, L_bare T (by omega), L_central, abs_le]
    have hp : 0 ≤ 4*(u:ℝ)/T := by positivity
    constructor <;> linarith only [hp, padded_log_gap ρ T h, outer_gap T h₂]
  · have he : L (degree (padded ρ T h)) =
        L ((2*T+u).choose u) + L ((2*T-1).choose T) + L (degree ρ) + δ := by
      unfold δ
      ring
    have hd := congrArg exp he
    unfold L at hd
    rwa [exp_add, exp_add, exp_add, exp_log (Nat.cast_pos.mpr (degree_pos _)),
      exp_log (Nat.cast_pos.mpr (choose_pos (by omega))),
      exp_log (Nat.cast_pos.mpr (choose_pos (by omega))),
      exp_log (Nat.cast_pos.mpr (degree_pos _))] at hd

/-- An approximation retaining the exact central binomial coefficient. -/
theorem padded_log_approx (h₂ : 2*u < T) :
    |L (degree (padded ρ T h)) - (L (degree ρ) + L T.centralBinom - L 2 +
      (u:ℝ)*L (2*T) - F u)| ≤ ((u:ℝ)^2+4*u)/T := by
  have hs := shift_bound (2*T) u (by omega)
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hp : (u:ℝ)^2 / ((2*T:ℕ):ℝ) ≤ (u:ℝ)^2/T :=
    div_le_div_of_nonneg_left (by positivity) ht (Nat.cast_le.mpr (by omega))
  rw [L_central, add_div, abs_le]
  constructor <;> linarith only [hp, hs, padded_log_gap ρ T h, outer_gap T h₂,
    show 0 ≤ (u:ℝ)^2/T by positivity, show 0 ≤ 4*(u:ℝ)/T by positivity]

theorem padded_log_main (h₂ : 2*u < T) (hs : u^2 ≤ T) :
    |L (degree (padded ρ T h)) - (2*(T:ℝ)*L 2 - L T/2 +
      (u:ℝ)*L (2*T) + L (degree ρ) - F u)| ≤ 5 := by
  have ht : 0 < T := by omega
  have hu : ((u:ℝ)^2 + 4*u)/T ≤ 3 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr ht)]
    exact_mod_cast (show u^2 + 4*u ≤ 3*T by omega)
  have ha := abs_le.mp ((padded_log_approx ρ T h h₂).trans hu)
  have hb := abs_le.mp (central_log T ht)
  rw [L_central] at ha
  rw [abs_le]
  constructor <;> linarith only [ha, hb, L_two]

end HookLean.Appendix
