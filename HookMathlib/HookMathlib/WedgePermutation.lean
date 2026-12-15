import HookMathlib.WedgeSubset
import HookMathlib.YoungTensor
import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior powers of the permutation representation

In the exterior basis the diagonal entry of a permutation is zero
unless the subset is fixed. Otherwise the corresponding minor is a
permutation matrix with determinant the sign on the marked block.
-/

noncomputable section
namespace HookLean.Young
open Equiv Set.powersetCard exteriorPower

variable {n j : ℕ}

abbrev permRep (n : ℕ) := Representation.ofMulAction ℂ (Perm (Fin n)) (Fin n)

private theorem minor_det {f : Fin n → Bool} (e : Fin j ≃ Fiber f true) (g : Perm (Fin n)) :
    (Matrix.of fun i k => if g (e i).val = (e k).val then (1 : ℂ) else 0).det =
      (weight f id g : ℂ) := by
  rw [weight]
  split
  next h =>
    let p := e.symm.permCongr (fiberPerm f g h true)
    have hp (i : Fin j) : (e (p i)).val = g (e i).val := by
      simp [p, permCongr_apply, fiberPerm]
    have hm : Matrix.of (fun i k => if g (e i).val = (e k).val then (1 : ℂ) else 0) =
        (1 : Matrix (Fin j) (Fin j) ℂ).submatrix p id := by
      ext i k
      simp only [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply, ← hp, id_eq,
        ← Subtype.ext_iff, e.apply_eq_iff_eq]
    rw [hm, Matrix.det_permute, Matrix.det_one, mul_one, Perm.sign_permCongr]
    simp
  next h =>
    obtain ⟨x,hx,he⟩ := exits_marked f g h
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    rw [Int.cast_zero]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro k
    rw [Matrix.of_apply, hi, ite_eq_right]
    exact fun eq => he (eq.symm ▸ (e k).prop)

private theorem wedge_diag (s : Set.powersetCard (Fin n) j) (g : Perm (Fin n)) :
    let b := (MonoidAlgebra.basis (Fin n) ℂ).exteriorPower j
    b.repr ((permRep n).exteriorPower j g (b s)) s =
      (weight (sliceEquiv n j s).val id g : ℂ) := by
  dsimp only
  rw [basis_repr_apply, basis_apply, ιMulti_family, Representation.exteriorPower_apply_ιMulti,
    ιMultiDual_apply_ιMulti, ← minor_det (sliceOrder s)]
  congr 1
  ext i k
  rw [Matrix.of_apply, Matrix.of_apply, Module.Basis.coord_apply, Function.comp_apply,
    Function.comp_apply, permRep, MonoidAlgebra.basis_apply, Representation.ofMulAction_single,
    Perm.smul_def, ← MonoidAlgebra.basis_apply, Module.Basis.repr_self, Finsupp.single_apply,
    sliceOrder_val, sliceOrder_val]

-- Use the same finite universal quantifier as the polymorphic youngChar.
attribute [-instance] Bool.instDecidableForallOfDecidablePred in
theorem permWedge_character (j : ℕ) (g : Perm (Fin n)) :
    ((permRep n).exteriorPower j).character g = (youngChar id (Hooks.sliceSizes n j) g : ℂ) := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ
    ((MonoidAlgebra.basis (Fin n) ℂ).exteriorPower j), Matrix.trace, youngChar, Int.cast_sum]
  refine Fintype.sum_equiv (sliceEquiv n j) _ _ fun s => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  exact wedge_diag s g

/-- The induced description of the wedge in the restriction argument
of Section 7. This includes both endpoints. -/
theorem permWedge_induced (f : Coloring n (Hooks.sliceSizes n j)) :
    Nonempty (((permRep n).exteriorPower j).Equiv (signedYoung ℂ id f).ρ) := by
  apply Representation.nonempty_equiv_of_character_eq
  funext g
  rw [permWedge_character, FDRep.character_ρ, signedYoung_character]

end HookLean.Young
