import TauCeti.Combinatorics.Young.Partitions

/-!
# Padding a diagram with an outer hook

First add a row of length `T` and then a column of height `T`. The original
diagram is translated one step down and one step right. The result has
`T` rows, first row of length `T+1`, and exactly `2T` additional cells.
-/

namespace HookLean.Appendix
open YoungDiagram

theorem width_le (D : YoungDiagram) : D.rowLen 0 ≤ D.card := by
  rw [rowLen_eq_card]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem height_le (D : YoungDiagram) : D.colLen 0 ≤ D.card := by
  simpa only [rowLen_transpose, card_transpose] using width_le D.transpose

variable (D : YoungDiagram) (T : ℕ)

/-- Adjoin a positive row at least as long as any existing one. -/
def consRow (hw : D.rowLen 0 ≤ T) (_ht : 0 < T) : YoungDiagram :=
  ofRowLens (T :: D.rowLens) (by
    apply List.Pairwise.sortedGE
    refine List.pairwise_cons.mpr ⟨?_, D.rowLens_sorted.pairwise⟩
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [get_rowLens]
    exact (D.rowLen_anti 0 i (Nat.zero_le _)).trans hw)

section
variable (hw : D.rowLen 0 ≤ T) (ht : 0 < T)

theorem rowLens_consRow : (consRow D T hw ht).rowLens = T :: D.rowLens := by
  apply rowLens_ofRowLens_eq_self
  intro x hx
  rcases List.mem_cons.mp hx with rfl | h
  · exact ht
  · exact D.pos_of_mem_rowLens x h

theorem card_consRow : (consRow D T hw ht).card = T + D.card := by
  rw [← sum_rowLens_eq_card, rowLens_consRow, List.sum_cons, sum_rowLens_eq_card]

theorem height_consRow : (consRow D T hw ht).colLen 0 = D.colLen 0 + 1 := by
  rw [← length_rowLens, rowLens_consRow, List.length_cons, length_rowLens]

theorem top_consRow : (consRow D T hw ht).rowLen 0 = T := by
  rw [← getD_rowLens, rowLens_consRow]
  rfl

theorem rest_consRow (i : ℕ) : (consRow D T hw ht).rowLen (i+1) = D.rowLen i := by
  rw [← getD_rowLens, rowLens_consRow, ← getD_rowLens]
  rfl

theorem drop_consRow : (consRow D T hw ht).dropRows 1 = D := by
  apply rowLen_injective
  funext i
  rw [rowLen_dropRows, Nat.add_comm, rest_consRow]

theorem colLen_consRow {j : ℕ} (hj : j < T) :
    (consRow D T hw ht).colLen j = D.colLen j + 1 := by
  have hp : 0 < (consRow D T hw ht).colLen j := by
    rw [← mem_iff_lt_colLen, mem_iff_lt_rowLen, top_consRow]
    exact hj
  have he := colLen_dropRows (consRow D T hw ht) 1 j
  rw [drop_consRow] at he
  omega

end

variable (h : D.card < T)

def withTop : YoungDiagram :=
  consRow D T ((width_le D).trans h.le) (Nat.zero_le _ |>.trans_lt h)

theorem top_withTop : (withTop D T h).rowLen 0 = T := top_consRow ..

theorem height_withTop : (withTop D T h).colLen 0 = D.colLen 0 + 1 := height_consRow ..

theorem drop_withTop : (withTop D T h).dropRows 1 = D := drop_consRow ..

theorem card_withTop : (withTop D T h).card = T + D.card := card_consRow ..

def frame : YoungDiagram :=
  (consRow (withTop D T h).transpose T (by
    rw [rowLen_transpose, height_withTop]
    exact Nat.succ_le_of_lt ((height_le D).trans_lt h)) (Nat.zero_le _ |>.trans_lt h)).transpose

theorem height_frame : (frame D T h).colLen 0 = T := by
  rw [frame, colLen_transpose, top_consRow]

theorem top_frame : (frame D T h).rowLen 0 = T+1 := by
  rw [frame, rowLen_transpose, height_consRow, colLen_transpose, top_withTop]

theorem rest_frame {i : ℕ} (hi : i+1 < T) : (frame D T h).rowLen (i+1) = D.rowLen i + 1 := by
  rw [frame, rowLen_transpose, colLen_consRow _ _ _ _ hi, colLen_transpose, withTop, rest_consRow]

theorem drop_frame : (frame D T h).transpose.dropRows 1 = (withTop D T h).transpose := by
  rw [frame, transpose_transpose, drop_consRow]

theorem card_frame : (frame D T h).card = 2*T + D.card := by
  rw [frame, card_transpose, card_consRow, card_transpose, card_withTop]
  omega

/-- The enlargement `E_T(ρ)` of Appendix A.1. -/
def padded {u : ℕ} (ρ : Nat.Partition u) (T : ℕ) (h : u < T) : Nat.Partition (2*T+u) :=
  (frame (ofPartition ρ) T (by rwa [card_ofPartition])).toPartition
    (by rw [card_frame, card_ofPartition])

theorem height_padded {u : ℕ} (ρ : Nat.Partition u) (T : ℕ) (h : u < T) :
    (padded ρ T h).parts.card = T := by
  rw [← colLen_zero_ofPartition, padded, ofPartition_toPartition, height_frame]

end HookLean.Appendix
