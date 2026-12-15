import HookMathlib.AppendixCentral

/-!
# Four factorials at nearly equal arguments

The unshifted multinomial coefficient factors into three central
binomial coefficients. Each of the shifts in Appendix A.2 is at most
six times the square root of the smallest argument.
-/

namespace HookLean.Appendix

private theorem small_shift (s T k : ℕ) (hs : 0 < s) (hT : s^2 ≤ T) (hk : k ≤ 6*s) :
    0 ≤ F (T+k) - F T - (k:ℝ)*L T ∧
    F (T+k) - F T - (k:ℝ)*L T ≤ 36 := by
  have hT' := (pow_pos hs 2).trans_le hT
  have h := shift_bound T k hT'
  refine ⟨h.1, h.2.trans ((div_le_iff₀ (by positivity : 0 < (T:ℝ))).mpr ?_)⟩
  have hk' := Nat.pow_le_pow_left hk 2
  have : k^2 ≤ 36*T := by linarith
  exact_mod_cast this

/-- Uniform multinomial estimate. The scale `s²` is common to both
the outer and inner diagrams, while `T` may be either `s²` or `2s²`. -/
theorem multinomial_log (s T d e f n : ℕ) (hs : 0 < s) (hT : s^2 ≤ T) (hT' : T ≤ 2*s^2)
    (hD : d+e+f ≤ 6*s) (hn : n = 4*T+(d+e+f)) :
    |F n - F (T+d) - F (T+e) - F (T+f) - F T - ((n:ℝ)*L 4 - 3*L s)| ≤ 120 := by
  have hp := pow_pos hs 2
  have hp' := hp.trans_le hT
  have hx := abs_le.mp (four_log T hp')
  have hd := small_shift s T d hs hT (by omega)
  have he := small_shift s T e hs hT (by omega)
  have hf := small_shift s T f hs hT (by omega)
  have h := small_shift s (4*T) (d+e+f) hs (by omega) hD
  have hu := L_interval hp hT hT'
  rw [L_pow, Nat.cast_ofNat] at hu
  rw [L_mul (by decide) hp', Nat.cast_add, Nat.cast_add] at h
  rw [hn, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_add, abs_le]
  constructor <;> linarith only [h, hu, hx, hd, he, hf]

end HookLean.Appendix
