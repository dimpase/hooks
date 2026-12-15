import HookMathlib.AppendixDimension
import HookMathlib.AppendixFrame

/-!
# Removing a boundary row from a hook product

Hooks in the remaining diagram have their original lengths. The new row
contributes a descending factorial with an increment equal to the height
of the old diagram in each column.
-/

namespace HookLean.Appendix
open YoungDiagram Finset

theorem hooks_positive (D : YoungDiagram) : 0 < hooks D := D.prod_hookLength_pos

theorem hooks_transpose (D : YoungDiagram) : hooks D.transpose = hooks D :=
  D.prod_hookLength_transpose

theorem hooks_split (D : YoungDiagram) :
    hooks D = (∏ j ∈ range (D.rowLen 0), D.hookLength (0,j)) * hooks (D.dropRows 1) := by
  rw [hooks, D.prod_cells_eq_prod_range (Nat.le_succ _), prod_range_succ', mul_comm, hooks,
    (D.dropRows 1).prod_cells_eq_prod_range (show (D.dropRows 1).colLen 0 ≤ D.colLen 0 by
      rw [colLen_dropRows]
      omega)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [rowLen_dropRows, Nat.add_comm 1 i]
  refine prod_congr rfl fun j _ => ?_
  simp only [hookLength_def, armLength_def, legLength_def, rowLen_dropRows, colLen_dropRows,
    Nat.add_comm 1 i]
  omega

/-- The hook lengths in a new top row over columns of heights `f`. -/
def boundary (T : ℕ) (f : ℕ → ℕ) : ℕ := ∏ j ∈ range T, (T-j + f j)

theorem hooks_consRow (D : YoungDiagram) (T : ℕ) (hw : D.rowLen 0 ≤ T) (ht : 0 < T) :
    hooks (consRow D T hw ht) = boundary T D.colLen * hooks D := by
  rw [hooks_split, drop_consRow, top_consRow, boundary]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  simp only [hookLength_def, armLength_def, legLength_def, top_consRow, colLen_consRow D T hw ht h]
  omega

theorem boundary_split {T : ℕ} (h : 0 < T) (f : ℕ → ℕ) :
    boundary T f = (T + f 0) * boundary (T-1) (fun j => f (j+1)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [boundary, prod_range_succ', mul_comm, Nat.sub_zero, boundary, Nat.succ_sub_one]
  simp only [Nat.succ_sub_succ_eq_sub]

theorem hooks_frame (D : YoungDiagram) (T : ℕ) (h : D.card < T) :
    hooks (frame D T h) = (2*T) * boundary (T-1) D.rowLen * (boundary T D.colLen * hooks D) := by
  rw [frame, hooks_transpose, hooks_consRow, hooks_transpose,
    boundary_split (Nat.zero_le _ |>.trans_lt h)]
  have hcol : (withTop D T h).transpose.colLen = (withTop D T h).rowLen :=
    funext fun i => colLen_transpose _ i
  rw [hcol, top_withTop, ← two_mul, withTop, hooks_consRow]
  simp only [rest_consRow]

end HookLean.Appendix
