import TauCeti.Combinatorics.Young.Sum
import TauCeti.RepresentationTheory.Symmetric.Specht.Module

/-!
# Concatenating columns of numbered tableaux

When row lengths add, the columns of the resulting diagram are the
multiset union of the columns of the two summands. A height-preserving
matching places each source column intact in a target column. The labels
can be assigned by any prescribed equivalence on the two label sets.
-/

noncomputable section
namespace HookLean.Semigroup
open TauCeti YoungTableau YoungDiagram Equiv

variable {D E F : YoungDiagram}

abbrev LabelSplit (D E F : YoungDiagram) := Fin D.card ⊕ Fin E.card ≃ Fin F.card

/-- The two sets of columns remain disjoint, with their original row indices. -/
structure Joined (e : LabelSplit D E F) (s : YoungTableau D) (t : YoungTableau E)
    (u : YoungTableau F) : Prop where
  left_row : ∀ i, u.rowIndex (e (.inl i)) = s.rowIndex i
  right_row : ∀ j, u.rowIndex (e (.inr j)) = t.rowIndex j
  left_col : ∀ i j, u.colIndex (e (.inl i)) = u.colIndex (e (.inl j)) ↔
    s.colIndex i = s.colIndex j
  right_col : ∀ i j, u.colIndex (e (.inr i)) = u.colIndex (e (.inr j)) ↔
    t.colIndex i = t.colIndex j
  separate : ∀ i j, u.colIndex (e (.inl i)) ≠ u.colIndex (e (.inr j))

private def colOf (s : YoungTableau D) (i : Fin D.card) : Fin (D.rowLen 0) :=
  ⟨s.colIndex i, snd_lt_of_rowLen_zero_le_of_mem le_rfl
    ((mem_cells _).mp (s.symm i).property)⟩

private theorem colOf_height (s : YoungTableau D) (i : Fin D.card) :
    s.rowIndex i < D.colLen (colOf s i) :=
  mem_iff_lt_colLen.mp ((mem_cells _).mp (s.symm i).property)

private theorem label_eq (s : YoungTableau D) {i j : Fin D.card} (hr : s.rowIndex i = s.rowIndex j)
    (hc : colOf s i = colOf s j) : i = j :=
  s.symm.injective (Subtype.ext (Prod.ext hr (congrArg Fin.val hc)))

theorem exists_joined (h : ∀ i, F.rowLen i = D.rowLen i + E.rowLen i)
    (e : LabelSplit D E F) (s : YoungTableau D) (t : YoungTableau E) :
    ∃ u, Joined e s t u := by
  obtain ⟨c,hL,hR⟩ := exists_equiv_colLen_of_rowLen_eq_add h
  let row : Fin D.card ⊕ Fin E.card → ℕ := Sum.elim s.rowIndex t.rowIndex
  let col : Fin D.card ⊕ Fin E.card → Fin (D.rowLen 0) ⊕ Fin (E.rowLen 0) :=
    Sum.map (colOf s) (colOf t)
  have mem (i) : (row i, (c (col i)).val) ∈ F := by
    rw [mem_iff_lt_colLen]
    cases i with
    | inl i =>
      change s.rowIndex i < F.colLen (c (.inl (colOf s i)))
      rw [hL]
      exact colOf_height s i
    | inr i =>
      change t.rowIndex i < F.colLen (c (.inr (colOf t i)))
      rw [hR]
      exact colOf_height t i
  let fill : Fin D.card ⊕ Fin E.card → F.cells :=
    fun i => ⟨(row i, (c (col i)).val), (mem_cells _).mpr (mem i)⟩
  have hi : Function.Injective fill := by
    intro i j hij
    have hr : row i = row j := congrArg (fun x : F.cells => x.val.1) hij
    have hc : col i = col j := c.injective (Fin.ext (congrArg (fun x : F.cells => x.val.2) hij))
    cases i <;> cases j <;> simp only [col, Sum.map_inl, Sum.map_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at hc
    · exact congrArg Sum.inl (label_eq s hr hc)
    · exact congrArg Sum.inr (label_eq t hr hc)
  have hj : Function.Bijective fill := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, ?_⟩
    rw [Fintype.card_congr e, Fintype.card_fin, Fintype.card_coe]
  let u : YoungTableau F := (Equiv.ofBijective fill hj).symm.trans e
  have hu (i) : u.symm (e i) = fill i := by
    simp only [u, symm_trans_apply, symm_symm, symm_apply_apply, ofBijective_apply]
  have hc (i j) : u.colIndex (e i) = u.colIndex (e j) ↔ col i = col j := by
    rw [colIndex, colIndex, hu, hu]
    exact Fin.val_inj.trans c.injective.eq_iff
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [rowIndex, hu]
    rfl
  · intro i
    rw [rowIndex, hu]
    rfl
  · intro i j
    rw [hc]
    simp only [col, Sum.map_inl, Sum.inl.injEq]
    exact Fin.ext_iff
  · intro i j
    rw [hc]
    simp only [col, Sum.map_inr, Sum.inr.injEq]
    exact Fin.ext_iff
  · intro i j h
    exact Sum.inl_ne_inr ((hc _ _).mp h)

end HookLean.Semigroup
