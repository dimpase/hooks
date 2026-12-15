import HookMathlib.AppendixCubic
import HookMathlib.AppendixEquivalent
import HookMathlib.Cubic

/-!
# Appendix A — Dimension ratios for Littlewood–Richardson coefficients

* `lr_le_ratio` gives the bound from restriction, for arbitrary partitions.
* `padding` collects Proposition A.1 with explicit rates. The asymptotic
  statements are `pad_exponent_limit` and the sharper `pad_equivalent`.
* `cubic` gives Proposition A.2 with uniform constants. The corresponding
  asymptotic statement is `cubic_theta`.

All dimensions agree with those of the complex Specht modules, by
`degree_complex`.
-/

namespace HookLean.Appendix
open TauCeti Filter Real

theorem degree_standard {n : ℕ} (ρ : Nat.Partition n) :
    degree ρ = standardCount (YoungDiagram.ofPartition ρ) := finrank_spechtModule ρ

theorem degree_squares (n : ℕ) :
    ∑ ρ : Nat.Partition n, (degree ρ)^2 = n.factorial := sum_finrank_spechtModule_sq n

theorem degree_le_sqrt {n : ℕ} (ρ : Nat.Partition n) :
    (degree ρ:ℝ) ≤ √(n.factorial : ℝ) := by
  have h : (degree ρ)^2 ≤ n.factorial := by
    rw [← degree_squares]
    exact Finset.single_le_sum (f := fun τ => (degree τ)^2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ρ)
  exact le_sqrt_of_sq_le (by exact_mod_cast h)

/-- Proposition A.1. The error bound is independent of the split and
the shapes. For the exponential estimates we can start at size two. -/
theorem padding {v w : ℕ} (γ : Nat.Partition (v+w)) (α : Nat.Partition v)
    (β : Nat.Partition w) (hm : 0 < v+w) :
    Young.lr (padOuter γ) (padInner α (v+w) (by omega)) (padInner β (v+w) (by omega)) =
      Young.lr γ α β ∧
    (padOuter γ).parts.sum = paddedN (v+w) ∧
    (padOuter γ).parts.card = 2*scale (v+w) ∧
    (∃ ε : ℝ, |ε| ≤ 40/((v+w:ℕ):ℝ) ∧
      padRatio γ α β = (paddedN (v+w):ℝ) ^ ((1:ℝ)/2+ε)) ∧
    (2 ≤ v+w →
      ExpDegree (paddedN (v+w)) (padOuter γ) ∧
      ExpDegree (paddedN (v+w)) (padInner α (v+w) (by omega)) ∧
      ExpDegree (paddedN (v+w)) (padInner β (v+w) (by omega))) :=
  ⟨pad_lr γ α β, padOuter_size γ, padOuter_height γ,
    ⟨padExponent γ α β, pad_uniform γ α β hm, pad_power γ α β⟩, three_exponential γ α β⟩

/-- The size of the enlarged diagram outgrows every fixed power. -/
theorem paddedN_superpolynomial (k : ℕ) :
    Tendsto (fun m : ℕ => (paddedN m:ℝ)/(m:ℝ)^k) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (k+1)] with m hm
  have hp : 0 < m := by omega
  have hsq : m ≤ m^2 := by nlinarith
  have hu : m*m^k ≤ paddedN m := by
    rw [mul_comm, ← pow_succ]
    have h₁ := Nat.pow_le_pow_left (Nat.le_add_right m 2) (k+1)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < m+2) (hm.trans hsq)
    unfold paddedN scale
    omega
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast hu

/-- Proposition A.2. These constants hold for every positive `s`. -/
theorem cubic (s : ℕ) (hs : 0 < s) :
    (cubicGamma s hs).parts.sum = 8*s^2+6*s ∧
    (cubicGamma s hs).parts.card = 2*s^2+3 ∧
    Young.lr (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) = s+1 ∧
    exp (-522) * ((8*s^2+6*s:ℕ):ℝ)^3 ≤
      ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) ∧
    ratio (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) ≤
      exp 522 * ((8*s^2+6*s:ℕ):ℝ)^3 := by
  rw [← YoungDiagram.colLen_zero_ofPartition]
  exact ⟨Nat.Partition.parts_sum _, height_gamma s hs, cubic_lr s hs, cubic_ratio_bounds s hs⟩

end HookLean.Appendix
