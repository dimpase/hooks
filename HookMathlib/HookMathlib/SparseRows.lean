import HookLean.SparseInput
import HookMathlib.ExpansionAxis
import HookMathlib.ExpansionJTInput

/-!
# Reading the sparse calculator's row lists

The diagonal positions selected by the calculator are exactly the
initial interval of length equal to the Durfee rank. Each column
length is computed by counting the rows that reach it.
-/

namespace HookLean.Sparse
open Young YoungDiagram

private theorem diag (D : YoungDiagram) :
    ((List.range D.rowLens.length).filter (fun i => i < D.rowLens.getD i 0)) =
      List.range D.durfeeSize := by
  have iff (i : ℕ) : i < D.rowLens.getD i 0 ↔ i < D.durfeeSize := by
    rw [getD_rowLens, ← mem_iff_lt_rowLen, mk_mem_iff_lt_durfeeSize]
  have hl : D.durfeeSize ≤ D.rowLens.length := by
    by_contra! h
    have he := (iff _).mpr h
    simp [List.getD_eq_getElem?_getD] at he
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hl
  rw [hm, List.range_add, List.filter_append]
  have hd : ((List.range D.durfeeSize).filter (fun i => i < D.rowLens.getD i 0)) =
      List.range D.durfeeSize := by
    apply List.filter_eq_self.mpr
    simpa only [decide_eq_true_eq, iff, List.mem_range] using
      (show ∀ i : ℕ, i < D.durfeeSize → i < D.durfeeSize from fun _ h => h)
  rw [hd, List.filter_eq_nil_iff.mpr, List.append_nil]
  simp only [List.mem_map, List.mem_range, decide_eq_true_eq, iff]
  rintro i ⟨j,_,rfl⟩
  omega

private theorem height {n : ℕ} (μ : n.Partition) (i : ℕ) :
    ((ofPartition μ).rowLens.filter (fun w => i < w)).length = (ofPartition μ).colLen i := by
  rw [rowLens_ofPartition_eq_sort_parts, colLen_ofPartition]
  exact congrArg (fun x : Multiset ℕ => (x.filter (fun w => i < w)).card)
    (Multiset.sort_eq μ.parts (· ≥ ·))

theorem fromRows_axis {n : ℕ} (μ : n.Partition) :
    fromRows (ofPartition μ).rowLens = axis μ := by
  rw [fromRows, diag]
  simp only [getD_rowLens, height, axis, frobeniusCoordinates,
    armLength_def, legLength_def, Nat.sub_sub]

theorem checked_rows (a : List ℕ) (ha : validRows a = true) :
    fromRows a = axis (JT.inputPartition a ha rfl) := by
  rw [← fromRows_axis]
  exact congrArg fromRows (JT.input_rows a ha rfl).symm

end HookLean.Sparse
