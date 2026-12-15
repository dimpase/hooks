import HookMathlib.CubicValid

/-!
# The filling is forced by the third-row zeroes

The top three rows use up the first three letters. Farther down,
strictness excludes all letters smaller than the prescribed one.
The ballot inequalities exclude all larger letters.
-/

noncomputable section
namespace HookLean.Appendix.Cubic
open YoungDiagram Finset

variable {s : ℕ} {hs : 0 < s} {M : ℕ → ℕ → ℕ}

theorem top (h : IsFilling s hs M) :
    M 2 0 ≤ s ∧ ∀ i k : ℕ, i < 3 → M i k = counts s (M 2 0) i k := by
  have a := h.rows 0
  have b := h.rows 1
  have c := h.rows 2
  have d := h.content_le 0 3
  have e := h.content_le 1 3
  have f := h.content_le 2 3
  have u := h.width 0 1 (by decide)
  have v := h.width 0 2 (by decide)
  have w := h.width 1 2 (by decide)
  have i₁ := h.strict 0 0
  rw [skew_length] at a b c
  rw [rowLen_alpha] at d e f
  rw [rowLen_alpha,rowLen_alpha] at i₁
  norm_num [sum_range_succ] at a b c d e f i₁
  refine ⟨by omega, fun i k hi => ?_⟩
  have hw := h.width i k
  unfold counts point
  rcases show i = 0 ∨ i = 1 ∨ i = 2 from by omega with rfl|rfl|rfl <;> norm_num at hw ⊢ <;> split_ifs <;> subst_vars <;> omega

theorem exhausted (h : IsFilling s hs M) (k : ℕ) (hk : k < 3) :
    ∑ i ∈ range 3, M i k = (ofPartition (cubicAlpha s hs)).rowLen k := by
  rw [sum_congr rfl (g := fun i => counts s (M 2 0) i k)
    (fun i hi => (top h).2 i k (mem_range.mp hi)),letter_prefix,rowLen_alpha]
  have := (top h).1
  rcases show k = 0 ∨ k = 1 ∨ k = 2 from by omega with rfl|rfl|rfl <;> norm_num <;> omega

private theorem early_zero (h : IsFilling s hs M) (i k : ℕ)
    (hi : 3 ≤ i) (hk : k < 3) : M i k = 0 := by
  have ha := h.content_le k (i+1)
  rw [sum_range_succ, ← exhausted h k hk] at ha
  have hb : ∑ j ∈ range 3, M j k ≤ ∑ j ∈ range i, M j k :=
    sum_le_sum_of_subset (range_subset_range.mpr hi)
  omega

theorem blank (h : IsFilling s hs M) (i k : ℕ) (hi : 3 ≤ i)
    (he : ¬ (s^2+3 ≤ i ∧ i < 2*s^2+3)) : M i k = 0 := by
  have ha := h.rows_le i (k+1)
  rw [sum_range_succ,skew_length,ite_eq_right (by omega),ite_eq_right he] at ha
  omega

theorem no_small (h : IsFilling s hs M) (l : ℕ) :
    ∑ k ∈ range (3+l), M (s^2+3+l) k = 0 := by
  induction l with
  | zero =>
    exact sum_eq_zero fun k hk => early_zero h _ _ (by omega) (mem_range.mp hk)
  | succ l ih =>
    have hl := h.strict (s^2+3+l) (3+l)
    rw [ih,rowLen_alpha,rowLen_alpha] at hl
    rw [← add_assoc, ← add_assoc]
    split_ifs at hl <;> omega

theorem no_large (h : IsFilling s hs M) (k : ℕ) (hk : 3 ≤ k) :
    ∑ i ∈ range (s^2+k), M i k = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    apply sum_eq_zero
    intro i hi
    have := mem_range.mp hi
    by_cases he : i < 3
    · exact h.width i 3 he
    · exact blank h _ _ (by omega) (by omega)
  | succ k hk ih =>
    have hl := h.ballot k (s^2+k)
    rw [ih] at hl
    exact Nat.eq_zero_of_le_zero hl

theorem tail_zero (h : IsFilling s hs M) (i k : ℕ) (hi : s^2+3 ≤ i)
    (hne : k ≠ i-s^2) : M i k = 0 := by
  obtain hk|hk := lt_or_gt_of_ne hne
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (no_small h l) k (mem_range.mpr (by omega))
  · exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
      (no_large h k (by omega)) i (mem_range.mpr (by omega))

theorem forced (h : IsFilling s hs M) (i k : ℕ) : M i k = counts s (M 2 0) i k := by
  by_cases hi : i < 3
  · exact (top h).2 i k hi
  simp only [counts, show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, ↓reduceIte]
  split
  next he =>
    unfold point
    split
    next hk =>
      have hc := h.rows i
      rw [skew_length,ite_eq_right hi,ite_eq_left he] at hc
      rw [← hc]
      exact (sum_eq_single_of_mem (f := M i) k (mem_range.mpr (show k < i+1 by omega))
        fun k' _ hne => tail_zero h _ _ he.1 (hk ▸ hne)).symm
    next hk => exact tail_zero h i k he.1 hk
  next he => exact blank h i k (by omega) he

end HookLean.Appendix.Cubic
