import HookMathlib.AppendixCubicHooks
import HookMathlib.AppendixDegreeLog
import HookMathlib.AppendixMultinomial

/-!
# Degrees of the two partitions in the cubic family

First bound the logarithms of the linear factors in the hook-length
identity. The factorial estimate then gives a single uniform bound on
the logarithmic error for both degrees.
-/

namespace HookLean.Appendix
open YoungDiagram

private theorem correction_log (s x y z l : ℕ) (hs : 0 < s) (hxy : x = y+s)
    (hyz : y = z+s) (hz : s^2 ≤ z) (hx : x ≤ 5*s^2) (hl : l ≤ 2*s^2) :
    |L z + L (x-y+1) + L (x-z+2) + L (y-z+1)
      - L (x+1) - L (x+l+2) - L (y+l+1) - L (z+l) + 3*L s| ≤ 40 := by
  have hp := pow_pos hs 2
  have hss : s ≤ s^2 := by nlinarith
  have h₂ (a : ℕ) (h₁ : s^2 ≤ a) (h₂ : a ≤ 10*s^2) :
      2*L s ≤ L a ∧ L a ≤ 2*L s + 10 := by
    simpa only [L_pow, Nat.cast_ofNat] using L_interval hp h₁ h₂
  have h₁ (a : ℕ) (h₁ : s ≤ a) (h₂ : a ≤ 4*s) :
      L s ≤ L a ∧ L a ≤ L s + 4 := by
    simpa only [Nat.cast_ofNat] using L_interval hs h₁ h₂
  have ha := h₂ z hz (by omega)
  have hb := h₂ (x+1) (by omega) (by omega)
  have hc := h₂ (x+l+2) (by omega) (by omega)
  have hd := h₂ (y+l+1) (by omega) (by omega)
  have he := h₂ (z+l) (by omega) (by omega)
  have hf := h₁ (x-y+1) (by omega) (by omega)
  have hg := h₁ (x-z+2) (by omega) (by omega)
  have hh := h₁ (y-z+1) (by omega) (by omega)
  rw [abs_le]
  constructor <;> linarith only [ha, hb, hc, hd, he, hf, hg, hh]

private theorem three_log {n : ℕ} (ρ : Nat.Partition n) (s l f : ℕ)
    (hs : 0 < s) (hl : s^2 ≤ l) (hl' : l ≤ 2*s^2) (hf : f ≤ s)
    (hn : n = 4*l+3*f+3*s)
    (hρ : ofPartition ρ = three (l+(f+2*s)) (l+(f+s)) (l+f) l
      (by omega) (by omega) (by have := pow_pos hs 2; omega)) :
    |L (degree ρ) - ((n:ℝ)*L 4 - 6*L s)| ≤ 160 := by
  have hss : s ≤ s^2 := by nlinarith
  have hlp : 0 < l := by omega
  have hM := abs_le.mp (multinomial_log s l (f+2*s) (f+s) f n hs hl hl' (by omega) (by omega))
  have hC := abs_le.mp (correction_log s (l+(f+2*s)) (l+(f+s)) (l+f) l hs
    (by omega) (by omega) (by omega) (by omega) hl')
  have h := congrArg L (three_degree _ _ _ _ _ _ _ ρ hρ)
  have hp := degree_pos ρ
  simp (disch := positivity) only [L_mul] at h
  unfold F at hM
  rw [abs_le]
  constructor <;> linarith only [hM, hC, h]

theorem alpha_log (s : ℕ) (hs : 0 < s) :
    |L (degree (cubicAlpha s hs)) - (((4*s^2+3*s : ℕ):ℝ)*L 4 - 6*L s)| ≤ 160 := by
  apply three_log _ s (s^2) 0 hs le_rfl (by omega) (by omega) (by omega)
  rw [cubicAlpha, ofPartition_toPartition]
  simp only [zero_add, add_zero]

theorem gamma_log (s : ℕ) (hs : 0 < s) :
    |L (degree (cubicGamma s hs)) - (((8*s^2+6*s : ℕ):ℝ)*L 4 - 6*L s)| ≤ 160 := by
  apply three_log _ s (2*s^2) s hs (by omega) le_rfl le_rfl (by omega)
  rw [cubicGamma, ofPartition_toPartition]
  simp only [show s+2*s = 3*s by omega, ← two_mul]

end HookLean.Appendix
