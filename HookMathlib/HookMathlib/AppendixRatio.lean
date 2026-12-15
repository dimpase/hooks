import HookMathlib.AppendixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The uniform half-power estimate in Appendix A.1

Write the enlarged dimension ratio as `N^(1/2+ε)`. We bound `|ε|` by
`40/m`, independently of the three original partitions and of the
split `m = v+w`. This implies the claimed limit along every family.
-/

noncomputable section
namespace HookLean.Appendix
open Real Filter
open scoped Topology

variable {u v w m : ℕ}

private theorem pad_bound (ρ : Nat.Partition u) (hu : u ≤ m)
    (t : ℕ) (ht : scale m ≤ t) :
    |L (degree (padded ρ t ((hu.trans_lt (scale_lt _)).trans_le ht))) -
      (2*(t:ℝ)*L 2 - L t/2 + (u:ℝ)*L (2*t))| ≤ 5 + u*L (m+2) := by
  have h := scale_two m
  have hs := (Nat.pow_le_pow_left hu 2).trans ((scale_square m).le.trans ht)
  have hd := abs_le.mp (padded_log_main ρ t (by omega) (by omega) hs)
  rw [abs_le]
  constructor <;> linarith only [hd, L_degree_bounds ρ, F_bound u (m+2) (by omega)]

section
variable (γ : Nat.Partition (v+w)) (α : Nat.Partition v) (β : Nat.Partition w)

theorem pad_log_ratio (hm : 0 < v+w) :
    |log (padRatio γ α β) - L (paddedN (v+w))/2| ≤ 40*((v+w:ℕ):ℝ)*L (v+w+2) := by
  have ht := scale_pos (v+w)
  have h₂ : 0 < 2 := by decide
  have hg := abs_le.mp (pad_bound γ (m := v+w) le_rfl (2*scale (v+w)) (by omega))
  have ha := abs_le.mp (pad_bound α (m := v+w) (by omega) _ le_rfl)
  have hb := abs_le.mp (pad_bound β (m := v+w) (by omega) _ le_rfl)
  rw [L_mul h₂ (mul_pos h₂ ht), L_mul h₂ ht, Nat.cast_mul, Nat.cast_ofNat] at hg
  rw [L_mul h₂ ht] at ha hb
  have hle := L_mono (show 2 ≤ v+w+2 by omega)
  have hp : 1 ≤ ((v+w:ℕ):ℝ) := by exact_mod_cast hm
  have h₁ := mul_le_mul hp hle (L_nonneg _) (Nat.cast_nonneg (α := ℝ) _)
  have h₃ := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (v+w))
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) (v+w)) (L_nonneg 2)
  rw [padRatio, log_ratio, padOuter, padInner, padInner, abs_le]
  rw [Nat.cast_add] at h₁ h₃ h₄ hg ⊢
  constructor <;> linarith only [hg, ha, hb, h₁, h₃, h₄, L_two, L_paddedN (v+w)]

/-- Error in the exponent of the enlarged ratio. -/
def padExponent : ℝ := log (padRatio γ α β) / L (paddedN (v+w)) - 1/2

theorem pad_power :
    padRatio γ α β = (paddedN (v+w):ℝ) ^ ((1:ℝ)/2 + padExponent γ α β) := by
  have hp : 0 < (paddedN (v+w):ℝ) := by
    have := scale_pos (v+w)
    unfold paddedN
    positivity
  rw [rpow_def_of_pos hp, padExponent, add_sub_cancel, ← L,
    mul_div_cancel₀ _ (L_paddedN_pos _).ne', exp_log (padRatio_pos ..)]

/-- A uniform rate for the `o(1)` term valid from `m = 1` onwards. -/
theorem pad_uniform (hm : 0 < v+w) :
    |padExponent γ α β| ≤ 40/((v+w:ℕ):ℝ) := by
  have hp := L_paddedN_pos (v+w)
  have hl := (L_paddedN (v+w)).1
  rw [L_scale] at hl
  have he (a b : ℝ) (hb : 0 < b) : a/b-1/2 = (a-b/2)/b := by field_simp
  rw [padExponent, he _ _ hp, abs_div, abs_of_pos hp,
    div_le_div_iff₀ hp (Nat.cast_pos.mpr hm)]
  refine (mul_le_mul_of_nonneg_right (pad_log_ratio γ α β hm) (by positivity)).trans ?_
  linarith only [hl]

end

/-- Along arbitrary growing families the exponent error vanishes, even
when the two individual inner sizes are not monotone. -/
theorem pad_exponent_limit {ι : Type*} {l : Filter ι} {v w : ι → ℕ}
    (γ : ∀ i, Nat.Partition (v i+w i)) (α : ∀ i, Nat.Partition (v i))
    (β : ∀ i, Nat.Partition (w i)) (hm : Tendsto (fun i => v i + w i) l atTop) :
    Tendsto (fun i => padExponent (γ i) (α i) (β i)) l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _)
    ?_ (tendsto_const_nhds (x := (40:ℝ)) |>.div_atTop (tendsto_natCast_atTop_iff.mpr hm))
  filter_upwards [hm.eventually (eventually_ge_atTop 1)] with i hi
  exact pad_uniform _ _ _ hi

end HookLean.Appendix
