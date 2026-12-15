import HookMathlib.AppendixRatio
import HookMathlib.AppendixStirling

/-!
# Splitting the factorial shifts in Appendix A.1

For a split `m = v+w` the three shifts have quotient asymptotic to
`2^m / choose m v`. The error in the logarithm is at most `15/m`
for all `m ≥ 2`. The same estimate holds when the boundary errors of
the three padded diagrams are included.
-/

noncomputable section
namespace HookLean.Appendix
open Real Filter
open scoped Topology Asymptotics

variable {u m t v w : ℕ}

theorem scale_error (hm : 2 ≤ m) (hu : u ≤ m) (ht : scale m ≤ t) :
    ((u:ℝ)^2+4*u)/t ≤ 5/(m:ℝ) := by
  have hp := (scale_pos m).trans_le ht
  have hp' : 0 < m := by omega
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ : u^2 + 4*u ≤ m^2 + 4*m := by
    have := Nat.pow_le_pow_left hu 2
    omega
  have h₂ : (m^2+4*m)*m ≤ 5*(m+2)^4 := by nlinarith [Nat.zero_le (m^3)]
  have h₃ := (Nat.mul_le_mul_right m h₁).trans (h₂.trans
    (Nat.mul_le_mul_left 5 ((scale_fourth m hm).trans ht)))
  exact_mod_cast h₃

theorem rate_limit {ι : Type*} {l : Filter ι} {M : ι → ℕ} {f : ι → ℝ}
    (hm : Tendsto M l atTop) (h : ∀ i, 2 ≤ M i → |f i| ≤ 15/(M i:ℝ)) :
    Tendsto f l (𝓝 0) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun i => abs_nonneg _)
    ?_ (tendsto_const_nhds (x := (15:ℝ)) |>.div_atTop (tendsto_natCast_atTop_iff.mpr hm))
  filter_upwards [hm.eventually (eventually_ge_atTop 2)] with i hi
  exact h i hi

/-- Main term for the three binomials involving the original sizes. -/
def splitMain (v w : ℕ) : ℝ := (2:ℝ)^(v+w) / ((v+w).choose v:ℝ)

theorem splitMain_pos (v w : ℕ) : 0 < splitMain v w :=
  div_pos (by positivity) (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))

theorem splitMain_log (v w : ℕ) :
    log (splitMain v w) = ((v+w:ℕ):ℝ)*L 2 - (F (v+w) - F v - F w) := by
  rw [splitMain, Nat.choose_symm_add, log_div (by positivity)
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne', log_pow, ← L_choose_add]
  simp only [L, Nat.cast_ofNat]

/-- Predicted logarithm for one factorial shift. -/
def shift (u t : ℕ) : ℝ := (u:ℝ)*L (2*t) - F u

theorem combine_shifts (v w : ℕ) {g a b : ℝ}
    (hg : |g - shift (v+w) (2*scale (v+w))| ≤ 5/((v+w:ℕ):ℝ))
    (ha : |a - shift v (scale (v+w))| ≤ 5/((v+w:ℕ):ℝ))
    (hb : |b - shift w (scale (v+w))| ≤ 5/((v+w:ℕ):ℝ)) :
    |g - a - b - log (splitMain v w)| ≤ 15/((v+w:ℕ):ℝ) := by
  have ht := scale_pos (v+w)
  have h₂ : 0 < 2 := by decide
  rw [shift, L_mul h₂ (mul_pos h₂ ht)] at hg
  rw [shift] at ha hb
  rw [splitMain_log, abs_le]
  have hd : 15/((v+w:ℕ):ℝ) = 3 * (5/((v+w:ℕ):ℝ)) := by ring
  rw [Nat.cast_add] at hg ha hb hd ⊢
  constructor <;> linarith only [abs_le.mp hg, abs_le.mp ha, abs_le.mp hb, hd]

private theorem bin_shift (hm : 2 ≤ m) (hu : u ≤ m) (ht : scale m ≤ t) :
    |L ((2*t+u).choose u) - shift u t| ≤ 5/(m:ℝ) := by
  have hp := (scale_pos m).trans_le ht
  have he := scale_error hm hu (show scale m ≤ 2*t by omega)
  have hs := shift_bound (2*t) u (by omega)
  rw [L_choose_add, shift, abs_le]
  have hu' : (u:ℝ)^2/((2*t:ℕ):ℝ) ≤ ((u:ℝ)^2+4*u)/((2*t:ℕ):ℝ) :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
  constructor <;> linarith only [he, hs, hu', show 0 ≤ 5/(m:ℝ) by positivity]

/-- Quotient of the three shifted factorial binomials. -/
def splitQuotient (v w : ℕ) : ℝ :=
  ((4*scale (v+w)+(v+w)).choose (v+w) : ℝ) /
    (((2*scale (v+w)+v).choose v : ℝ) * ((2*scale (v+w)+w).choose w : ℝ))

theorem splitQuotient_pos (v w : ℕ) : 0 < splitQuotient v w := by
  unfold splitQuotient
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))

theorem split_error (hm : 2 ≤ v+w) :
    |log (splitQuotient v w) - log (splitMain v w)| ≤ 15/((v+w:ℕ):ℝ) := by
  have hp (a b : ℕ) : ((a+b).choose b:ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  rw [splitQuotient, log_div (hp _ _) (mul_ne_zero (hp _ _) (hp _ _)), log_mul (hp _ _) (hp _ _),
    ← sub_sub, show 4*scale (v+w) = 2*(2*scale (v+w)) by omega]
  exact combine_shifts v w (bin_shift hm le_rfl (by omega))
    (bin_shift hm (by omega) le_rfl) (bin_shift hm (by omega) le_rfl)

theorem split_equivalent {ι : Type*} {l : Filter ι} {v w : ι → ℕ}
    (hm : Tendsto (fun i => v i + w i) l atTop) :
    (fun i => splitQuotient (v i) (w i)) ~[l] fun i => splitMain (v i) (w i) :=
  equivalent_of_log (Eventually.of_forall fun _ => splitQuotient_pos ..)
    (Eventually.of_forall fun _ => splitMain_pos ..)
    (rate_limit hm fun _ h => split_error h)

end HookLean.Appendix
