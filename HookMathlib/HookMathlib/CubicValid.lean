import HookMathlib.CubicCounts

/-!
# Column strictness and the ballot inequalities for the cubic family

The partial sums in the two directions are checked independently.
A single parameter j ranging from zero through s gives valid fillings.
-/

noncomputable section
namespace HookLean.Appendix.Cubic
open YoungDiagram Finset

variable {s j : ℕ}

abbrev IsFilling (s : ℕ) (hs : 0 < s) (M : ℕ → ℕ → ℕ) :=
  Valid (ofPartition (cubicAlpha s hs)) (ofPartition (cubicGamma s hs))
    (ofPartition (cubicAlpha s hs)) M

theorem strict (hs : 0 < s) (hj : j ≤ s) (i x : ℕ) :
    (ofPartition (cubicAlpha s hs)).rowLen (i+1) + ∑ k ∈ range (x+1), counts s j (i+1) k ≤
      (ofPartition (cubicAlpha s hs)).rowLen i + ∑ k ∈ range x, counts s j i k := by
  have ht := Nat.pow_pos (n := 2) hs
  rw [rowLen_alpha,rowLen_alpha,row_prefix,row_prefix]
  match i with
  | 0 | 1 | 2 => norm_num; split_ifs <;> omega
  | i+3 =>
    simp only [show i+3+1 ≠ 0 by omega, show i+3+1 ≠ 1 by omega, show i+3+1 ≠ 2 by omega,
      show i+3 ≠ 0 by omega, show i+3 ≠ 1 by omega, show i+3 ≠ 2 by omega, ↓reduceIte]
    split_ifs <;> omega

theorem ballot (hs : 0 < s) (hj : j ≤ s) (k x : ℕ) :
    ∑ i ∈ range (x+1), counts s j i (k+1) ≤ ∑ i ∈ range x, counts s j i k := by
  have ht := Nat.pow_pos (n := 2) hs
  rw [letter_prefix,letter_prefix]
  match k with
  | 0 | 1 | 2 => norm_num; split_ifs <;> omega
  | k+3 =>
    simp only [show k+3+1 ≠ 0 by omega, show k+3+1 ≠ 1 by omega, show k+3+1 ≠ 2 by omega,
      show k+3 ≠ 0 by omega, show k+3 ≠ 1 by omega, show k+3 ≠ 2 by omega, ↓reduceIte]
    split_ifs <;> omega

theorem valid (hs : 0 < s) (hj : j ≤ s) : IsFilling s hs (counts s j) where
  le := by
    rintro ⟨i,k⟩ h
    rw [mem_iff_lt_rowLen, rowLen_alpha] at h
    rw [mem_iff_lt_rowLen, rowLen_gamma]
    split_ifs at * <;> omega
  width := by
    intro i k hi
    unfold counts point
    split_ifs <;> omega
  rows := by
    intro i
    rw [row_prefix,skew_length]
    split_ifs <;> omega
  strict := strict hs hj
  content := by
    intro k
    rw [height_gamma,letter_prefix,rowLen_alpha]
    split_ifs <;> omega
  ballot := ballot hs hj

end HookLean.Appendix.Cubic
