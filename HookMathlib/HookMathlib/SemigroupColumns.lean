import HookMathlib.SemigroupShape
import HookMathlib.SemigroupWords
import Mathlib.GroupTheory.Perm.Finite

/-!
# Column permutations of concatenated tableaux

Every column permutation restricts to the two sources, since the label
sets attached to source columns are disjoint. The resulting bijection
both multiplies the signs and concatenates the row words in the two
polytabloid expansions.
-/

noncomputable section
namespace HookLean.Semigroup.Joined
open TauCeti YoungTableau Equiv

variable {D E F : YoungDiagram} {e : LabelSplit D E F}
  {s : YoungTableau D} {t : YoungTableau E} {u : YoungTableau F}
  (h : Joined e s t u)

/-- Combine two permutations of source columns. -/
def combine (x : colSubgroup s × colSubgroup t) : colSubgroup u :=
  ⟨e.permCongr (Perm.sumCongr x.1.val x.2.val), by
    apply mem_colSubgroup.mpr
    intro k
    obtain ⟨i,rfl⟩ := e.surjective k
    rw [permCongr_apply, symm_apply_apply]
    cases i with
    | inl i => exact (h.left_col _ _).mpr (mem_colSubgroup.mp x.1.property i)
    | inr j => exact (h.right_col _ _).mpr (mem_colSubgroup.mp x.2.property j)⟩

theorem combine_injective : Function.Injective h.combine := by
  intro x y he
  have hp : (x.1.val, x.2.val) = (y.1.val, y.2.val) :=
    Perm.sumCongrHom_injective (e.permCongr.injective (congrArg Subtype.val he))
  exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))

theorem combine_surjective : Function.Surjective h.combine := by
  intro w
  obtain ⟨σ,hσ⟩ := e.permCongr.surjective w.val
  have hp (k) : u.colIndex (e (σ k)) = u.colIndex (e k) := by
    have hh := mem_colSubgroup.mp w.property (e k)
    rwa [← hσ, permCongr_apply, symm_apply_apply] at hh
  have hl : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
    rintro _ ⟨i,rfl⟩
    cases he : σ (.inl i) with
    | inl i' => exact ⟨i',rfl⟩
    | inr j =>
      have hh := hp (.inl i)
      rw [he] at hh
      exact (h.separate i j hh.symm).elim
  obtain ⟨⟨p,q⟩, hσ'⟩ := Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hl
  subst σ
  have hL : p ∈ colSubgroup s := mem_colSubgroup.mpr fun i =>
    (h.left_col (p i) i).mp (hp (.inl i))
  have hR : q ∈ colSubgroup t := mem_colSubgroup.mpr fun i =>
    (h.right_col (q i) i).mp (hp (.inr i))
  exact ⟨(⟨p,hL⟩,⟨q,hR⟩), Subtype.ext hσ⟩

def colEquiv : colSubgroup s × colSubgroup t ≃ colSubgroup u :=
  Equiv.ofBijective h.combine ⟨h.combine_injective, h.combine_surjective⟩

theorem equiv_val (x : colSubgroup s × colSubgroup t) :
    (h.colEquiv x).val = e.permCongr (Perm.sumCongr x.1.val x.2.val) := rfl

theorem sign (x : colSubgroup s × colSubgroup t) :
    ((Perm.sign (h.colEquiv x).val : ℤ) : ℚ) =
      ((Perm.sign x.1.val : ℤ) : ℚ) * ((Perm.sign x.2.val : ℤ) : ℚ) := by
  rw [h.equiv_val, Perm.sign_permCongr, Perm.sign_sumCongr,
    Units.val_mul, Int.cast_mul]

theorem left_word (x : colSubgroup s × colSubgroup t) (i : Fin D.card) :
    tabRow ((h.colEquiv x).val • u.tabloid) (e (.inl i)) =
      tabRow (x.1.val • s.tabloid) i := by
  have he : (h.colEquiv x).val (e (.inl (x.1.val⁻¹ i))) = e (.inl i) := by
    rw [h.equiv_val, permCongr_apply, symm_apply_apply]
    simp
  rw [tabRow_smul, tabRow_smul, tabRow_tableau, tabRow_tableau, ← he]
  exact (congrArg u.rowIndex ((h.colEquiv x).val.symm_apply_apply _)).trans (h.left_row _)

theorem right_word (x : colSubgroup s × colSubgroup t) (i : Fin E.card) :
    tabRow ((h.colEquiv x).val • u.tabloid) (e (.inr i)) =
      tabRow (x.2.val • t.tabloid) i := by
  have he : (h.colEquiv x).val (e (.inr (x.2.val⁻¹ i))) = e (.inr i) := by
    rw [h.equiv_val, permCongr_apply, symm_apply_apply]
    simp
  rw [tabRow_smul, tabRow_smul, tabRow_tableau, tabRow_tableau, ← he]
  exact (congrArg u.rowIndex ((h.colEquiv x).val.symm_apply_apply _)).trans (h.right_row _)

end HookLean.Semigroup.Joined
