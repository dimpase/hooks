import HookMathlib.AppendixShift

/-!
# The leading term of the prescribed-coefficient ratio

This is the asymptotic equivalent in the proof of Proposition A.1.
All estimates are uniform in the shapes and the split of the size,
so they hold along any family with total size tending to infinity.
-/

noncomputable section
namespace HookLean.Appendix
open Real Filter
open scoped Topology Asymptotics

variable {u v w m t : ℕ}

private def degreeShift (ρ : Nat.Partition u) (t : ℕ) (h : u < t) : ℝ :=
  L (degree (padded ρ t h)) - L (degree ρ) - L t.centralBinom + L 2

private theorem degree_shift (ρ : Nat.Partition u) (hm : 2 ≤ m)
    (hu : u ≤ m) (ht : scale m ≤ t) :
    |degreeShift ρ t ((hu.trans_lt (scale_lt _)).trans_le ht) - shift u t| ≤ 5/(m:ℝ) := by
  have hp := scale_two m
  have he := (padded_log_approx ρ t (by omega) (by omega)).trans (scale_error hm hu ht)
  rw [degreeShift, shift, abs_le]
  constructor <;> linarith only [abs_le.mp he]

/-- Uniform logarithmic error after extracting the bare-hook ratio. -/
theorem pad_ratio_error (γ : Nat.Partition (v+w)) (α : Nat.Partition v)
    (β : Nat.Partition w) (hm : 2 ≤ v+w) :
    |log (padRatio γ α β) - (bareLog (scale (v+w)) + log (splitMain v w) +
      log (ratio γ α β))| ≤ 15/((v+w:ℕ):ℝ) := by
  have hg := degree_shift γ hm le_rfl (t := 2*scale (v+w)) (by omega)
  have ha := degree_shift α hm (by omega) le_rfl
  have hb := degree_shift β hm (by omega) le_rfl
  have he := abs_le.mp (combine_shifts v w hg ha hb)
  unfold degreeShift at he
  rw [padRatio, padOuter, padInner, padInner, log_ratio, log_ratio, bareLog, abs_le]
  constructor <;> linarith only [he]

theorem scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_atTop_mono (fun m => (scale_lt m).le) tendsto_id

/-- The full asymptotic equivalent, including the constant `√(2π)`. -/
theorem pad_equivalent {ι : Type*} {l : Filter ι} {v w : ι → ℕ}
    (γ : ∀ i, Nat.Partition (v i+w i)) (α : ∀ i, Nat.Partition (v i))
    (β : ∀ i, Nat.Partition (w i)) (hm : Tendsto (fun i => v i + w i) l atTop) :
    (fun i => padRatio (γ i) (α i) (β i)) ~[l] fun i =>
      √(2*π*scale (v i + w i)) *
      ((2:ℝ)^(v i+w i) / ((v i+w i).choose (v i):ℝ)) * ratio (γ i) (α i) (β i) := by
  have ht (i : ι) : 0 < √(2*π*scale (v i + w i)) := by
    have := scale_pos (v i + w i)
    positivity
  refine equivalent_of_log (Eventually.of_forall fun _ => padRatio_pos ..)
    (Eventually.of_forall fun i => mul_pos (mul_pos (ht i) (splitMain_pos ..)) (ratio_pos ..)) ?_
  have he : Tendsto (fun i => log (padRatio (γ i) (α i) (β i)) -
      (bareLog (scale (v i+w i)) + log (splitMain (v i) (w i)) +
        log (ratio (γ i) (α i) (β i)))) l (𝓝 0) :=
    rate_limit hm fun _ h => pad_ratio_error _ _ _ h
  have hab := he.add (bare_log_limit.comp (scale_tendsto.comp hm))
  rw [add_zero] at hab
  apply hab.congr'
  filter_upwards with i
  simp only [Function.comp_apply]
  rw [show (2:ℝ)^(v i+w i) / ((v i+w i).choose (v i):ℝ) = splitMain (v i) (w i) from rfl,
    log_mul (mul_pos (ht i) (splitMain_pos ..)).ne' (ratio_pos ..).ne',
    log_mul (ht i).ne' (splitMain_pos ..).ne']
  ring

end HookLean.Appendix
