import HookMathlib.RestrictionLR
import HookMathlib.Kronecker
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose

/-!
# Specht characters on two blocks

Expand a class function on the product group in one variable at a time.
The coefficients are pairings against external products. For a restricted
Specht character these coefficients count Littlewood–Richardson tableaux.
We also record the effect of transposing all three shapes.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti ClassFunction

variable {m j n : ℕ}

private def fixSecond (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin j))) (y : Perm (Fin j)) :
    ClassFunction ℂ (Perm (Fin m)) :=
  ⟨fun x => f.val (x,y), mem_iff.mpr fun x g => by
    simpa only [Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one] using
      apply_conj f (g,1) (x,y)⟩

private def firstCoeff (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin j)))
    (α : Nat.Partition m) : ClassFunction ℂ (Perm (Fin j)) :=
  ⟨fun y => characterPairing (spechtClass α) (fixSecond f y), mem_iff.mpr fun y g => by
    apply congrArg (characterPairing (spechtClass α))
    ext x
    simpa only [fixSecond, Prod.mk_mul_mk, Prod.inv_mk, one_mul, inv_one, mul_one] using
      apply_conj f (1,g) (x,y)⟩

private theorem firstCoeff_pair (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin j)))
    (α : Nat.Partition m) (β : Nat.Partition j) :
    characterPairing (spechtClass β) (firstCoeff f α) =
      characterPairing (externalProduct (spechtClass α) (spechtClass β)) f := by
  simp only [firstCoeff, characterPairing_apply, fixSecond, externalProduct_apply, Nat.card_prod,
    Nat.cast_mul, mul_inv, Fintype.sum_prod_type_right, Prod.inv_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  ac_rfl

private theorem eval_specht_sum (f : ClassFunction ℂ (Perm (Fin n))) (x : Perm (Fin n)) :
    f.val x = ∑ α, characterPairing (spechtClass α) f * (spechtClass α).val x := by
  conv_lhs => rw [← (spechtCharacterBasis n).sum_repr f]
  simp only [Submodule.coe_sum, Finset.sum_apply, spechtCharacterBasis_repr, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, spechtCharacterBasis_apply, spechtClass]

/-- Specht expansion of a class function on the product of symmetric groups. -/
theorem product_class_expansion (f : ClassFunction ℂ (Perm (Fin m) × Perm (Fin j))) :
    f = ∑ α : Nat.Partition m, ∑ β : Nat.Partition j,
      characterPairing (externalProduct (spechtClass α) (spechtClass β)) f •
        externalProduct (spechtClass α) (spechtClass β) := by
  refine Subtype.ext (funext fun ⟨x,y⟩ => ?_)
  change (fixSecond f y).val x = _
  rw [eval_specht_sum]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    externalProduct_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  change (firstCoeff f α).val y * _ = _
  rw [eval_specht_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [firstCoeff_pair]
  ac_rfl

/-- Restriction to the two-block subgroup, including the full character equality. -/
theorem specht_restriction (μ : Nat.Partition (m+j)) :
    comap (Perm.finSumPermHom m j) (spechtClass μ) =
      ∑ α : Nat.Partition m, ∑ β : Nat.Partition j,
        (lr μ α β : ℂ) • externalProduct (spechtClass α) (spechtClass β) := by
  simp only [lr_eq_pairing]
  exact product_class_expansion _

/-- Twisting the three characters by the sign preserves the LR coefficient. -/
theorem lr_conjugate (μ : Nat.Partition (m+j)) (α : Nat.Partition m) (β : Nat.Partition j) :
    lr μ.conjugate α.conjugate β.conjugate = lr μ α β := by
  apply Nat.cast_injective (R := ℂ)
  rw [lr_eq_pairing, lr_eq_pairing, characterPairing_apply, characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [externalProduct_apply, comap_apply, map_inv, spechtClass_apply, spechtChar_inv,
    spechtChar_conjugate, Perm.finSumPermHom_apply, Perm.sign_finSumPerm, Units.val_mul,
    ← Int.cast_mul]
  congr 1
  rw [mul_mul_mul_comm (Perm.sign p.1 : ℤ),
    mul_mul_mul_comm ((Perm.sign p.1 : ℤ) * _), mul_mul_mul_comm (Perm.sign p.1 : ℤ),
    Int.units_coe_mul_self, Int.units_coe_mul_self, one_mul, one_mul]

end HookLean.Young
