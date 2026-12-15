import HookMathlib.AppendixPaddingLog
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Exact asymptotic constant from the bare hooks

The elementary bounds already suffice for both propositions. To retain
the leading constant in the intermediate equivalent of Appendix A.1 we
also evaluate the quotient of the three bare hooks by Stirling's formula.
-/

noncomputable section
namespace HookLean.Appendix
open Stirling Filter Real
open scoped Topology Asymptotics

theorem equivalent_of_log {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (hf : ∀ᶠ i in l, 0 < f i) (hg : ∀ᶠ i in l, 0 < g i)
    (h : Tendsto (fun i => log (f i) - log (g i)) l (𝓝 0)) : f ~[l] g := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have he := h.rexp
  rw [exp_zero] at he
  apply he.congr'
  filter_upwards [hf, hg] with i hi hj
  rw [exp_sub, exp_log hi, exp_log hj]
  rfl

private theorem L_stirling (n : ℕ) (hn : 0 < n) :
    log (stirlingSeq n) = F n - (L 2+L n)/2 - (n:ℝ)*(L n-1) := by
  rw [log_stirlingSeq_formula, log_mul (by norm_num) (by positivity),
    log_div (by positivity) (exp_pos _).ne', log_exp]
  unfold F L
  rw [Nat.cast_ofNat]
  ring

private theorem central_stirling (n : ℕ) (hn : 0 < n) :
    L n.centralBinom = log (stirlingSeq (2*n)) - 2*log (stirlingSeq n) +
      2*(n:ℝ)*L 2 - L n/2 := by
  rw [L_stirling _ (by omega), L_stirling _ hn, L_central,
    L_mul (by decide) hn, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Logarithm of the dimension ratio for bare outer hooks. -/
def bareLog (n : ℕ) : ℝ :=
  L (2*n).centralBinom - 2*L n.centralBinom + L 2

private theorem bare_stirling (n : ℕ) (hn : 0 < n) :
    bareLog n - log √(2*π*n) =
      log (stirlingSeq (4*n)) - 4*log (stirlingSeq (2*n)) + 4*log (stirlingSeq n) - log √π := by
  rw [bareLog, central_stirling _ (by omega), central_stirling _ hn, L_mul (by decide) hn,
    Nat.cast_mul, Nat.cast_ofNat, show 2*(2*n) = 4*n by omega, log_sqrt (by positivity),
    log_sqrt pi_pos.le, log_mul (by positivity) (by positivity), log_mul (by positivity) pi_pos.ne']
  unfold L
  rw [Nat.cast_ofNat]
  ring

theorem bare_log_limit :
    Tendsto (fun n => bareLog n - log √(2*π*n)) atTop (𝓝 0) := by
  have hs := tendsto_stirlingSeq_sqrt_pi.log (by positivity)
  have h₂ := hs.comp (tendsto_id.const_mul_atTop' (by decide : 0 < (2:ℕ)))
  have h₄ := hs.comp (tendsto_id.const_mul_atTop' (by decide : 0 < (4:ℕ)))
  have he := ((h₄.sub (h₂.const_mul 4)).add (hs.const_mul 4)).sub
    (tendsto_const_nhds (x := log √π))
  rw [show log √π - 4*log √π + 4*log √π - log √π = 0 by ring] at he
  apply he.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (bare_stirling n hn).symm

theorem bare_equivalent :
    (fun n : ℕ => ((4*n-1).choose (2*n):ℝ) / ((2*n-1).choose n:ℝ)^2) ~[atTop]
      fun n => √(2*π*(n:ℝ)) := by
  have hp (n : ℕ) (hn : 0 < n) : 0 < ((2*n-1).choose n:ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq (n : ℕ) (hn : 0 < n) : 0 < ((4*n-1).choose (2*n):ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply equivalent_of_log
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_pos (hq n hn) (pow_pos (hp n hn) 2)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have : 0 < n := hn
    positivity
  · apply bare_log_limit.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [log_div (hq n hn).ne' (pow_ne_zero 2 (hp n hn).ne'), log_pow, Nat.cast_ofNat]
    change bareLog n - _ = (L _ - 2*L _) - _
    rw [show 4*n = 2*(2*n) by omega, L_bare _ (by omega), L_bare _ (by omega), bareLog]
    ring

end HookLean.Appendix
