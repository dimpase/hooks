import HookLean.JacobiTrudi
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# Input lists of the character-table calculator

The validator is the Boolean condition on lists of numbers in `Compute.lean`.
A successful check identifies the original list, in the original order,
with the rows of a partition of the specified sum.
-/

namespace HookLean.JT

/-- The condition checked after parsing a comma-separated list of naturals. -/
def validInput (a : Point) : Bool :=
  !a.isEmpty && a.all (· > 0) && ((a.zip a.tail).all fun p => p.1 ≥ p.2)

private theorem sorted_of_zip (a : Point)
    (h : ((a.zip a.tail).all fun p => p.1 ≥ p.2) = true) : a.Pairwise (· ≥ ·) := by
  rw [← List.isChain_iff_pairwise]
  induction a with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        decide_eq_true_eq] at h
      exact List.isChain_cons_cons.mpr ⟨h.1, ih h.2⟩

/-- Packaging a checked list of rows as a partition preserves its sum. -/
def inputPartition (a : Point) (ha : validInput a = true) {n : ℕ}
    (hs : a.sum = n) : Nat.Partition n where
  parts := a
  parts_pos := by
    intro i hi
    simp only [validInput, Bool.and_eq_true] at ha
    exact of_decide_eq_true (List.all_eq_true.mp ha.1.2 i (Multiset.mem_coe.mp hi))
  parts_sum := (Multiset.sum_coe a).trans hs

theorem input_rows (a : Point) (ha : validInput a = true) {n : ℕ} (hs : a.sum = n) :
    (YoungDiagram.ofPartition (inputPartition a ha hs)).rowLens = a := by
  rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, inputPartition, Multiset.coe_sort]
  simp only [validInput, Bool.and_eq_true] at ha
  exact List.mergeSort_eq_self _ (sorted_of_zip a ha.2)

end HookLean.JT
