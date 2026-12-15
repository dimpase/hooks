import HookMathlib.AppendixTableaux
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Deleting an additive first row

If the top rows of the inner shape and the content add up to that of the
outer shape, the first skew row consumes every copy of the smallest
letter. Deleting it and lowering the other letters by one is reversible.
Both directions are defined on row counts, even if no tableaux exist.
-/

noncomputable section
namespace HookLean.Appendix
open TauCeti YoungDiagram Finset

variable {I O C : YoungDiagram} {M : ℕ → ℕ → ℕ}

private theorem dropped_row (A : YoungDiagram) (i : ℕ) :
    (A.dropRows 1).rowLen i = A.rowLen (i+1) := by
  rw [rowLen_dropRows, Nat.add_comm]

private theorem dropped_height (hO : 0 < O.colLen 0) :
    O.colLen 0 = (O.dropRows 1).colLen 0 + 1 := by
  rw [colLen_dropRows]
  omega

private theorem first_count (h : Valid I O C M) (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0) :
    M 0 0 = C.rowLen 0 := by
  simpa [hrow] using h.rows 0

private theorem no_first (h : Valid I O C M) (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0)
    (i : ℕ) : M (i+1) 0 = 0 := by
  have hs := h.content_le 0 (i+2)
  rw [sum_range_succ', first_count h hrow, sum_range_succ] at hs
  omega

private theorem remove_valid (h : Valid I O C M) (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0)
    (hO : 0 < O.colLen 0) :
    Valid (I.dropRows 1) (O.dropRows 1) (C.dropRows 1) (fun i k => M (i+1) (k+1)) where
  le := le_of_forall_rowLen_le fun i => by
    rw [dropped_row, dropped_row]
    exact rowLen_le_of_le h.le _
  width := fun i k hk => h.width _ _ (Nat.succ_lt_succ hk)
  rows := by
    intro i
    have hh := h.rows (i+1)
    rw [sum_range_succ', no_first h hrow, Nat.add_zero] at hh
    rw [dropped_row, dropped_row]
    exact hh
  strict := by
    intro i x
    have hh := h.strict (i+1) (x+1)
    rw [sum_range_succ', sum_range_succ' (f := M (i+1)), no_first h hrow, no_first h hrow,
      Nat.add_zero, Nat.add_zero] at hh
    rw [dropped_row, dropped_row]
    exact hh
  content := by
    intro k
    have hh := h.content (k+1)
    rw [dropped_height hO, sum_range_succ', h.width 0 _ (Nat.succ_pos k), Nat.add_zero] at hh
    rw [dropped_row]
    exact hh
  ballot := by
    intro k x
    have hh := h.ballot (k+1) (x+1)
    rw [sum_range_succ', sum_range_succ' (f := fun i => M i (k+1)), h.width 0 _ (Nat.succ_pos _),
      h.width 0 _ (Nat.succ_pos _), Nat.add_zero, Nat.add_zero] at hh
    exact hh

/-- Adjoin the missing row and the missing letter, both of multiplicity `c`. -/
private def restore (c : ℕ) (M : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, 0 => c
  | 0, _+1 => 0
  | _+1, 0 => 0
  | i+1, k+1 => M i k

private theorem restore_valid (h : Valid (I.dropRows 1) (O.dropRows 1) (C.dropRows 1) M)
    (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0) (hO : 0 < O.colLen 0) :
    Valid I O C (restore (C.rowLen 0) M) where
  le := by
    apply le_of_forall_rowLen_le
    intro i
    cases i with
    | zero => omega
    | succ i => simpa only [dropped_row] using rowLen_le_of_le h.le i
  width := by
    intro i k hik
    cases k with
    | zero => omega
    | succ k =>
      cases i with
      | zero => rfl
      | succ i => exact h.width i k (by omega)
  rows := by
    intro i
    cases i with
    | zero => simp [restore, hrow]
    | succ i =>
      rw [sum_range_succ']
      simpa only [restore, Nat.add_zero, dropped_row] using h.rows i
  strict := by
    intro i x
    cases i with
    | zero =>
      cases x with
      | zero => simpa [restore] using I.rowLen_anti 0 1 (by omega)
      | succ x =>
        have hh := h.rows_le 0 (x+1)
        have hi := rowLen_le_of_le h.le 0
        rw [dropped_row, dropped_row, Nat.zero_add] at hh hi
        have ho := O.rowLen_anti 0 1 (by omega)
        rw [sum_range_succ', sum_range_succ' (f := restore _ M 0)]
        simp only [restore, sum_const_zero, Nat.zero_add, Nat.add_zero]
        omega
    | succ i =>
      cases x with
      | zero => simpa [restore] using I.rowLen_anti (i+1) (i+2) (by omega)
      | succ x =>
        rw [sum_range_succ', sum_range_succ' (f := restore _ M (i+1))]
        simpa only [restore, Nat.add_zero, dropped_row] using h.strict i x
  content := by
    intro k
    rw [dropped_height hO, sum_range_succ']
    cases k with
    | zero => simp [restore]
    | succ k => simpa only [restore, Nat.add_zero, dropped_row] using h.content k
  ballot := by
    intro k x
    cases x with
    | zero => simp [restore]
    | succ x =>
      rw [sum_range_succ', sum_range_succ' (f := fun i => restore _ M i k)]
      cases k with
      | zero =>
        have hh := h.content_le 0 (x+1)
        rw [dropped_row] at hh
        simpa only [restore, Nat.add_zero, sum_const_zero, Nat.zero_add] using
          hh.trans (C.rowLen_anti 0 1 (by omega))
      | succ k => simpa only [restore, Nat.add_zero] using h.ballot k x

/-- Delete the first skew row and lower the other letters by one. -/
def deleteRow (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0) (hO : 0 < O.colLen 0) :
    LRTableau I O C ≃ LRTableau (I.dropRows 1) (O.dropRows 1) (C.dropRows 1) where
  toFun T := (remove_valid (valid_counts T) hrow hO).tableau
  invFun U := (restore_valid (valid_counts U) hrow hO).tableau
  left_inv T := by
    apply tableau_ext
    intro i k
    rw [Valid.tableau_counts]
    cases i <;> cases k
    · exact (first_count (valid_counts T) hrow).symm
    · exact (T.rowCount_eq_zero_of_lt (Nat.succ_pos _)).symm
    · exact (no_first (valid_counts T) hrow _).symm
    · exact Valid.tableau_counts _ _ _
  right_inv U := by
    apply tableau_ext
    intro i k
    rw [Valid.tableau_counts, Valid.tableau_counts]
    rfl

theorem lr_dropRows (hrow : O.rowLen 0 = I.rowLen 0 + C.rowLen 0) (hO : 0 < O.colLen 0) :
    Nat.card (LRTableau I O C) =
      Nat.card (LRTableau (I.dropRows 1) (O.dropRows 1) (C.dropRows 1)) :=
  Nat.card_congr (deleteRow hrow hO)

end HookLean.Appendix
