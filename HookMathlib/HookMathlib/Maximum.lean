import HookMathlib.Enlarge
import HookMathlib.FlowLower
import HookMathlib.HookMax

/-!
# The order of the largest hook multiplicity (Theorem 1.3)

We first bound the maximum between explicit integer quantities. A
staircase supplies the lower bound when the shorter side is long
enough to contain a full square. For smaller legs the lower bound
reduces to one. The constants in the last theorem depend only on r.
-/

noncomputable section
namespace HookLean.Young

variable {r n a b : ℕ}

theorem hookMax_upper (hr : 0 < r) (ha : a < n) :
    hookMax r n a ha ≤ 2^(2*r*r) * (shorter n a+1)^(2*r*(r-1)) := by
  rw [hookMax_shorter r ha]
  refine hookMax_le _ fun μ ν hμ hν => ?_
  obtain ⟨δ,_,h⟩ := upper_by_flow (shorter_lt ha) hμ hν
  exact h.trans (Flow.card_upper hr _ δ)

/-- The denominator in the side length of the independent box of integer flows. -/
def boxScale (r : ℕ) := 2*r*(r+1)*(8*r^2)

theorem boxScale_pos (hr : 0 < r) : 0 < boxScale r := by
  unfold boxScale
  positivity

theorem hookMax_lower_short (hr : 0 < r) (hb : b < n) (hs : 2*b+1 ≤ n) :
    (b / boxScale r + 1)^(2*r*(r-1)) ≤ hookMax r n b hb := by
  unfold boxScale
  rw [← Nat.div_div_eq_div_mul]
  by_cases h : b < 2*r*(r+1)
  · rw [Nat.div_eq_of_lt h, Nat.zero_div, zero_add, one_pow]
    exact hookMax_pos hr hb
  let s := b / (2*r*(r+1))
  have hs₁ : s ≤ b := Nat.div_le_self _ _
  have hs₂ : 2*(r*(r+1)*s) ≤ b := by
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_div_le b _
  have hr' : 2*r^2 ≤ b := by
    apply le_trans _ (le_of_not_gt h)
    rw [mul_assoc, pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have ht : s < r^2 + r*(r+1)*s := by
    have := Nat.le_mul_of_pos_left s (show 0 < r*(r+1) by positivity)
    have : 0 < r^2 := by positivity
    omega
  have hμ := staircase_separated r s
  apply (Flow.card_lower hr s).trans
  have hs₃ : ∀ t : ℕ, (t+1)/2 ≤ t := by intro t; omega
  have hs₄ : r^2 + r*(r+1)*s - s ≤ n-b := (Nat.sub_le _ _).trans (by omega)
  rw [← hook_flow_self (staircase r s) ht (hμ.mono (hs₃ s))]
  exact (le_hookMax ht hμ.rank.le hμ.rank.le).trans
    (hookMax_mono hr ht hb hs₁ hs₄)

theorem hookMax_lower (hr : 0 < r) (ha : a < n) :
    (shorter n a + 1)^(2*r*(r-1)) ≤
      (boxScale r)^(2*r*(r-1)) * hookMax r n a ha := by
  rw [hookMax_shorter r ha]
  have h := Nat.succ_le_of_lt (Nat.lt_mul_div_succ (shorter n a) (boxScale_pos hr))
  apply (Nat.pow_le_pow_left h _).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (hookMax_lower_short hr (shorter_lt ha) (shorter_le ha))

/-- **Theorem 1.3** with uniform positive rational constants. -/
theorem maximum_order (hr : 0 < r) :
    ∃ c C : ℚ, 0 < c ∧ 0 < C ∧ ∀ n a : ℕ, ∀ ha : a < n,
      c * (shorter n a + 1 : ℚ)^(2*r*(r-1)) ≤ (hookMax r n a ha : ℚ) ∧
      (hookMax r n a ha : ℚ) ≤ C * (shorter n a + 1 : ℚ)^(2*r*(r-1)) := by
  have hp : 0 < (boxScale r : ℚ) := by exact_mod_cast boxScale_pos hr
  refine ⟨((boxScale r : ℚ)^(2*r*(r-1)))⁻¹, 2^(2*r*r), by positivity, by positivity,
    fun n a ha => ⟨?_, ?_⟩⟩
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hookMax_lower hr ha
  · exact_mod_cast hookMax_upper hr ha

end HookLean.Young
