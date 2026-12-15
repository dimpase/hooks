import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Elementary logarithmic estimates for Appendix A

We use real logarithms only on natural numbers. A shift of a factorial
by `k` positions contributes `k * log n` with error at most `k²/n`.
This estimate is uniform even when the shift is of order `√n`.
-/

noncomputable section
namespace HookLean.Appendix

/-- Logarithm on naturals, with the standard value zero at zero. -/
def L (n : ℕ) : ℝ := Real.log n

/-- Logarithm of a factorial. -/
def F (n : ℕ) : ℝ := L n.factorial

theorem L_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : L (a*b) = L a + L b := by
  simp only [L, Nat.cast_mul]
  exact Real.log_mul (by positivity) (by positivity)

theorem L_pow (a b : ℕ) : L (a^b) = (b:ℝ) * L a := by
  simp only [L, Nat.cast_pow, Real.log_pow]

theorem L_nonneg (a : ℕ) : 0 ≤ L a := Real.log_natCast_nonneg _

theorem L_mono : Monotone L := by
  intro a b h
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simpa only [L, Nat.cast_zero, Real.log_zero] using L_nonneg b
  exact Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

theorem L_le (a : ℕ) : L a ≤ a := by
  rcases Nat.eq_zero_or_pos a with rfl|ha
  · simp [L]
  exact le_trans (Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr ha)) (by linarith)

theorem L_two : 1/2 ≤ L 2 ∧ L 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [Real.log_inv] at h
  norm_num [L]
  constructor <;> linarith [Real.log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]

theorem L_interval {a b c : ℕ} (hb : 0 < b) (h₁ : b ≤ a) (h₂ : a ≤ c*b) :
    L b ≤ L a ∧ L a ≤ L b + c := by
  have hc := Nat.pos_of_mul_pos_right ((lt_of_lt_of_le hb h₁).trans_le h₂)
  have h := L_mono h₂
  rw [L_mul hc hb] at h
  exact ⟨L_mono h₁, by linarith [L_le c]⟩

theorem F_bound (n b : ℕ) (h : n ≤ b) : 0 ≤ F n ∧ F n ≤ (n:ℝ)*L b := by
  refine ⟨L_nonneg _, ?_⟩
  rw [← L_pow]
  exact L_mono ((Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left h _))

theorem F_succ (n : ℕ) : F (n+1) = F n + L (n+1) := by
  rw [F, Nat.factorial_succ, L_mul (by omega) (Nat.factorial_pos n), add_comm]
  rfl

theorem log_gap (n a : ℕ) (hn : 0 < n) :
    0 ≤ L (n+a) - L n ∧ L (n+a) - L n ≤ (a:ℝ)/n := by
  refine ⟨sub_nonneg.mpr (L_mono (Nat.le_add_right _ _)), ?_⟩
  unfold L
  rw [← Real.log_div (by positivity) (by positivity), Nat.cast_add]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  field_simp
  linarith

theorem shift_bound (n k : ℕ) (hn : 0 < n) :
    0 ≤ F (n+k) - F n - (k:ℝ)*L n ∧
    F (n+k) - F n - (k:ℝ)*L n ≤ (k:ℝ)^2/n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := log_gap n (k+1) hn
    rw [← Nat.add_assoc] at h
    rw [← Nat.add_assoc, F_succ, Nat.cast_succ]
    rw [Nat.cast_add, Nat.cast_one] at h
    have haux : (k:ℝ)^2/n + (k+1:ℝ)/n ≤ (k+1:ℝ)^2/n := by
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [(Nat.cast_nonneg (α := ℝ) k)]
    constructor <;> linarith

end HookLean.Appendix
