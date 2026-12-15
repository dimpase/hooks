import HookMathlib.Ends

/-!
# Staircases outside the Durfee square

The two extensions are identical and have constant successive gaps.
The coefficient of a hook of leg at most twice the common gap is
therefore exactly the balanced flow count.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

variable {r s n : ℕ}

def stairEnds (r s : ℕ) : Ends r where
  len p := (r-p.2.val)*s
  anti _ := fun _ _ h => Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _)

theorem stairEnds_size (r s : ℕ) : (stairEnds r s).size = r^2 + r*(r+1)*s := by
  have hs : (∑ i : Fin r, (r-i.val)*s) * 2 = r*(r+1)*s := by
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => r-i), mul_right_comm]
    have he : (∑ i ∈ range r, (r-i)) = ∑ i ∈ range (r+1), i := by
      rw [sum_range_succ', Nat.add_zero, ← sum_range_reflect (fun i => i+1)]
      exact sum_congr rfl fun i hi => by have := mem_range.mp hi; omega
    rw [he, sum_range_id_mul_two, Nat.add_sub_cancel, mul_comm (r+1)]
  unfold Ends.size
  rw [add_assoc]
  simp only [stairEnds, ← Nat.mul_two, hs]

theorem stairEnds_gap (r s : ℕ) (p : Side r) : gap (stairEnds r s).diagram p = s := by
  rw [gap_eq (Ends.rank_diagram _), show (extension (stairEnds r s).diagram : Side r → ℕ) =
    (stairEnds r s).len from funext (Ends.extension_eq _)]
  simp only [nextEnd, stairEnds]
  split
  · rw [show r-p.2.val = (r-(p.2.val+1))+1 by omega, Nat.succ_mul, Nat.add_sub_cancel_left]
  · rw [show r-p.2.val = 1 by omega, one_mul, Nat.sub_zero]

def staircase (r s : ℕ) : Nat.Partition (r^2 + r*(r+1)*s) :=
  (stairEnds r s).shape (stairEnds_size r s)

theorem staircase_separated (r s : ℕ) : Separated r s (staircase r s) := by
  refine ⟨Ends.rank_shape .., fun p => ?_⟩
  rw [staircase, Ends.of_shape, stairEnds_gap]

theorem staircase_conjugate (r s : ℕ) : (staircase r s).conjugate = staircase r s := by
  apply ofPartition_injective
  rw [ofPartition_conjugate, staircase, Ends.of_shape]
  refine eq_of_line_eq (by rw [durfeeSize_transpose, Ends.rank_diagram])
    (Ends.rank_diagram (stairEnds r s)) ?_
  rintro ⟨b,i⟩
  cases b <;> simp [line, Ends.row, Ends.col, stairEnds]

end HookLean.Young
