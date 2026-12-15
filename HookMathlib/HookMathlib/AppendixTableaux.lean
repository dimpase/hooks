import TauCeti.Combinatorics.Young.LittlewoodRichardson.Basic

/-!
# Row counts of Littlewood–Richardson tableaux

We use zero-based row and letter indices. A valid matrix is triangular,
has prescribed row and letter sums, and satisfies column strictness and
the ballot condition written as inequalities on partial sums. No ambient
rectangle or extra cutoffs need to be chosen.
-/

noncomputable section
namespace HookLean.Appendix
open TauCeti YoungDiagram SkewSemistandardYoungTableau Finset

/-- The inequalities and sums for a tableau of shape `O / I` and content `C`. -/
structure Valid (I O C : YoungDiagram) (M : ℕ → ℕ → ℕ) : Prop where
  le : I ≤ O
  width : ∀ i k, i < k → M i k = 0
  rows : ∀ i, ∑ k ∈ range (i+1), M i k = O.rowLen i - I.rowLen i
  strict : ∀ i x, I.rowLen (i+1) + ∑ k ∈ range (x+1), M (i+1) k ≤
    I.rowLen i + ∑ k ∈ range x, M i k
  content : ∀ k, ∑ i ∈ range (O.colLen 0), M i k = C.rowLen k
  ballot : ∀ k x, ∑ i ∈ range (x+1), M i (k+1) ≤ ∑ i ∈ range x, M i k

variable {I O C : YoungDiagram} {M : ℕ → ℕ → ℕ}

theorem valid_counts (T : LRTableau I O C) : Valid I O C T.val.rowCount where
  le := T.val.le
  width := fun _ _ h => T.rowCount_eq_zero_of_lt h
  rows := fun i => T.sum_range_rowCount_of_lt (Nat.lt_succ_self i)
  strict := T.val.rowLen_add_sum_range_rowCount_succ_le
  content := fun k => (T.val.sum_range_rowCount_eq_content k le_rfl).trans (congrFun T.property.1 k)
  ballot := T.val.isLatticeWord_readingWord_iff.mp T.property.2

theorem tableau_ext {T U : LRTableau I O C}
    (h : ∀ i k, T.val.rowCount i k = U.val.rowCount i k) : T = U :=
  Subtype.ext (eq_of_rowCount_eq h)

namespace Valid
variable (h : Valid I O C M)
include h

theorem empty_row (i k : ℕ) (hi : O.colLen 0 ≤ i) : M i k = 0 := by
  by_cases hk : i < k
  · exact h.width i k hk
  · have hu : M i k ≤ ∑ a ∈ range (i+1), M i a :=
      single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
    rw [h.rows, rowLen_eq_zero_iff.mpr hi] at hu
    omega

theorem content_le (k x : ℕ) : ∑ i ∈ range x, M i k ≤ C.rowLen k := by
  rw [← h.content]
  by_cases hx : x ≤ O.colLen 0
  · exact sum_le_sum_of_subset (range_subset_range.mpr hx)
  · exact (sum_subset (range_subset_range.mpr (le_of_not_ge hx))
      fun i _ hi => h.empty_row i k (not_lt.mp (mt mem_range.mpr hi))).symm.le

theorem rows_of_gt (i x : ℕ) (hx : i < x) :
    ∑ k ∈ range x, M i k = O.rowLen i - I.rowLen i := by
  rw [← h.rows i]
  exact (sum_subset (range_subset_range.mpr hx)
    fun k _ hk => h.width i k (not_lt.mp (mt mem_range.mpr hk))).symm

theorem rows_le (i x : ℕ) : ∑ k ∈ range x, M i k ≤ O.rowLen i - I.rowLen i := by
  by_cases hi : i < x
  · exact (h.rows_of_gt i x hi).le
  · rw [← h.rows i]
    exact sum_le_sum_of_subset (range_subset_range.mpr (by omega))

private theorem sum_all (i : ℕ) :
    ∑ k ∈ range (O.colLen 0), M i k = O.rowLen i - I.rowLen i := by
  by_cases hi : i < O.colLen 0
  · exact h.rows_of_gt _ _ hi
  · have hh := le_of_not_gt hi
    simp only [h.empty_row i _ hh, sum_const_zero, rowLen_eq_zero_iff.mpr hh, Nat.zero_sub]

private theorem bounded (i k : ℕ) (hk : O.colLen 0 ≤ k) : M i k = 0 := by
  by_cases hi : i < k
  · exact h.width i k hi
  · exact h.empty_row _ _ (by omega)

private def filling : SkewSemistandardYoungTableau I O :=
  ofRowCount h.le (O.colLen 0) M h.sum_all h.strict

private theorem filling_counts (i k : ℕ) : h.filling.rowCount i k = M i k :=
  rowCount_ofRowCount h.le h.sum_all h.strict h.bounded i k

/-- Fill each row from left to right with the given multiplicities. -/
def tableau : LRTableau I O C := by
  refine ⟨h.filling, ?_, ?_⟩
  · funext k
    rw [← h.filling.sum_range_rowCount_eq_content k le_rfl, ← h.content]
    exact sum_congr rfl fun i _ => h.filling_counts i k
  · rw [isLatticeWord_readingWord_iff]
    simp only [h.filling_counts]
    exact h.ballot

@[simp] theorem tableau_counts (i k : ℕ) : h.tableau.val.rowCount i k = M i k :=
  h.filling_counts i k

end Valid

end HookLean.Appendix
