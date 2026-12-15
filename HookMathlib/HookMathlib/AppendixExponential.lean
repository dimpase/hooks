import HookMathlib.AppendixPadding
import HookMathlib.AppendixPaddingLog
import HookMathlib.AppendixScale

/-!
# The exponential dimensions of Appendix A.1

All three dimensions lie between `exp (N/20)` and `exp (3N)`
for all original sizes `m ≥ 2`.
-/

noncomputable section
namespace HookLean.Appendix
open Real

variable {m n u v w : ℕ}

/-- The enlarged outer partition, of size `4T+m`. -/
def padOuter (γ : Nat.Partition m) : Nat.Partition (2*(2*scale m)+m) :=
  padded γ (2*scale m) (by have := scale_lt m; omega)

/-- Enlarge either of the inner partitions, using the total size `m`. -/
def padInner (ρ : Nat.Partition u) (m : ℕ) (hu : u ≤ m) : Nat.Partition (2*scale m+u) :=
  padded ρ (scale m) (hu.trans_lt (scale_lt m))

/-- Dimension ratio of the three enlarged partitions. -/
def padRatio (γ : Nat.Partition (v+w)) (α : Nat.Partition v) (β : Nat.Partition w) : ℝ :=
  ratio (padOuter γ) (padInner α (v+w) (by omega)) (padInner β (v+w) (by omega))

theorem padRatio_pos (γ : Nat.Partition (v+w)) (α : Nat.Partition v) (β : Nat.Partition w) :
    0 < padRatio γ α β := ratio_pos ..

theorem padOuter_size (γ : Nat.Partition m) : (padOuter γ).parts.sum = paddedN m := by
  rw [Nat.Partition.parts_sum, paddedN]
  omega

theorem padOuter_height (γ : Nat.Partition m) : (padOuter γ).parts.card = 2*scale m :=
  height_padded ..

theorem pad_lr (γ : Nat.Partition (v+w)) (α : Nat.Partition v) (β : Nat.Partition w) :
    Young.lr (padOuter γ) (padInner α (v+w) (by omega)) (padInner β (v+w) (by omega)) =
      Young.lr γ α β := lr_padded γ α β _ (scale_lt _)

/-- Concrete upper and lower exponential bounds at a given total size. -/
def ExpDegree (N : ℕ) (ρ : Nat.Partition n) : Prop :=
  exp ((N:ℝ)/20) ≤ degree ρ ∧ (degree ρ:ℝ) ≤ exp (3*N)

theorem padded_exponential (ρ : Nat.Partition u) (hm : 2 ≤ m) (hu : u ≤ m)
    (t : ℕ) (ht : scale m ≤ t) (ht' : t ≤ 2*scale m) :
    ExpDegree (paddedN m) (padded ρ t ((hu.trans_lt (scale_lt _)).trans_le ht)) := by
  have hp := scale_two m
  have hsq := (Nat.pow_le_pow_left hu 2).trans ((scale_square m).le.trans ht)
  have hd := abs_le.mp (padded_log_main ρ t (by omega) (by omega) hsq)
  have h₂ := mul_le_mul_of_nonneg_left L_two.1 (Nat.cast_nonneg (α := ℝ) t)
  have h₃ := mul_le_mul_of_nonneg_left L_two.2 (Nat.cast_nonneg (α := ℝ) t)
  have h₄ := L_scale_bound hm hu ht'
  have h₅ := L_degree_bounds ρ
  have h₆ := F_bound u (2*t) (by omega)
  have h₇ : (256:ℝ) ≤ scale m := by exact_mod_cast scale_large _ hm
  have h₈ : (m:ℝ) ≤ scale m := Nat.cast_le.mpr (scale_lt m).le
  have h₉ : (scale m:ℝ) ≤ t := Nat.cast_le.mpr ht
  have h₁₀ : (t:ℝ) ≤ 2*scale m := by exact_mod_cast ht'
  have hN : (paddedN m:ℝ) = 4*scale m + (m:ℝ) := by
    rw [paddedN, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hl : (paddedN m:ℝ)/20 ≤ L (degree (padded ρ t (by omega))) ∧
      L (degree (padded ρ t (by omega))) ≤ 3*paddedN m := by
    constructor <;> linarith only [hd, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, hN,
      L_le t, L_nonneg t, Nat.cast_nonneg (α := ℝ) m]
  unfold L at hl
  have he := And.intro (exp_le_exp.mpr hl.1) (exp_le_exp.mpr hl.2)
  rwa [exp_log (Nat.cast_pos.mpr (degree_pos _))] at he

theorem three_exponential (γ : Nat.Partition (v+w)) (α : Nat.Partition v)
    (β : Nat.Partition w) (hm : 2 ≤ v+w) :
    ExpDegree (paddedN (v+w)) (padOuter γ) ∧
    ExpDegree (paddedN (v+w)) (padInner α (v+w) (by omega)) ∧
    ExpDegree (paddedN (v+w)) (padInner β (v+w) (by omega)) :=
  ⟨padded_exponential γ hm le_rfl _ (by omega) le_rfl,
   padded_exponential α hm (by omega) _ le_rfl (by omega),
   padded_exponential β hm (by omega) _ le_rfl (by omega)⟩

end HookLean.Appendix
