import HookMathlib.AppendixCubicDefs
import HookMathlib.AppendixTableaux

/-!
# The fillings of the cubic family

Indices start at zero. T is s². The three long rows have length
T+s in the skew shape. Parameter j counts copies of letter zero in
the third row. After the first three rows and T empty rows the
remaining T rows form a single column.
-/

noncomputable section
namespace HookLean.Appendix.Cubic
open YoungDiagram Finset

variable {s j i k x : ℕ}

def point (p v x : ℕ) := if x = p then v else 0

theorem point_sum (p v x : ℕ) :
    ∑ y ∈ range x, point p v y = if p < x then v else 0 := by
  simp [point]

/-- Row counts of the filling with parameter j. -/
def counts (s j i k : ℕ) :=
  if i = 0 then point 0 (s^2+s) k
  else if i = 1 then point 0 (s-j) k + point 1 (s^2+j) k
  else if i = 2 then point 0 j k + point 1 (s-j) k + point 2 (s^2) k
  else if s^2+3 ≤ i ∧ i < 2*s^2+3 then point (i-s^2) 1 k
  else 0

theorem row_prefix (s j i x : ℕ) :
    ∑ k ∈ range x, counts s j i k =
      if i = 0 then (if 0 < x then s^2+s else 0)
      else if i = 1 then (if 0 < x then s-j else 0) + (if 1 < x then s^2+j else 0)
      else if i = 2 then (if 0 < x then j else 0) + (if 1 < x then s-j else 0) +
        (if 2 < x then s^2 else 0)
      else if s^2+3 ≤ i ∧ i < 2*s^2+3 ∧ i-s^2 < x then 1
      else 0 := by
  unfold counts
  split_ifs <;> simp only [sum_add_distrib,point_sum,sum_const_zero] <;> try split_ifs
  all_goals omega

theorem count_letter (s j k i : ℕ) :
    counts s j i k =
      if k = 0 then point 0 (s^2+s) i + point 1 (s-j) i + point 2 j i
      else if k = 1 then point 1 (s^2+j) i + point 2 (s-j) i
      else if k = 2 then point 2 (s^2) i
      else if k < s^2+3 then point (s^2+k) 1 i
      else 0 := by
  unfold counts point
  split_ifs <;> omega

theorem letter_prefix (s j k x : ℕ) :
    ∑ i ∈ range x, counts s j i k =
      if k = 0 then (if 0 < x then s^2+s else 0) + (if 1 < x then s-j else 0) +
        (if 2 < x then j else 0)
      else if k = 1 then (if 1 < x then s^2+j else 0) + (if 2 < x then s-j else 0)
      else if k = 2 then (if 2 < x then s^2 else 0)
      else if k < s^2+3 ∧ s^2+k < x then 1
      else 0 := by
  simp only [count_letter]
  by_cases h₀ : k = 0
  · simp [h₀,sum_add_distrib,point_sum]
  by_cases h₁ : k = 1
  · simp [h₁,sum_add_distrib,point_sum]
  by_cases h₂ : k = 2
  · simp [h₂,point_sum]
  by_cases hk : k < s^2+3 <;> simp [h₀,h₁,h₂,hk,point_sum]

theorem skew_length (s : ℕ) (hs : 0 < s) (i : ℕ) :
    (ofPartition (cubicGamma s hs)).rowLen i - (ofPartition (cubicAlpha s hs)).rowLen i =
      if i < 3 then s^2+s else if s^2+3 ≤ i ∧ i < 2*s^2+3 then 1 else 0 := by
  rw [rowLen_alpha, rowLen_gamma]
  split_ifs <;> omega

end HookLean.Appendix.Cubic
