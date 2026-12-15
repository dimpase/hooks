import HookMathlib.YoungFrobenius
import TauCeti.RepresentationTheory.Symmetric.InductionProduct
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Restriction to two blocks and Littlewood–Richardson coefficients

We use the tableau definition of the Littlewood–Richardson coefficients.
Tau Ceti's finite-alphabet product rules for Schur polynomials and for
Frobenius characteristics lift to stable symmetric functions. Comparing
the two products and applying Frobenius reciprocity gives the multiplicity
of each pair of Specht characters in the two-block restriction.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti YoungDiagram ClassFunction

variable {m j n : ℕ}

/-- The number of Littlewood–Richardson tableaux of shape `μ / α` and content `β`. -/
def lr (μ : Nat.Partition n) (α : Nat.Partition m) (β : Nat.Partition j) : ℕ :=
  Nat.card (LRTableau (ofPartition α) (ofPartition μ) (ofPartition β))

theorem lr_zero_of_not_le {μ : Nat.Partition n} {α : Nat.Partition m}
    (h : ¬ofPartition α ≤ ofPartition μ) (β : Nat.Partition j) : lr μ α β = 0 :=
  @Nat.card_of_isEmpty _ (isEmpty_lrTableau_of_not_le h)

/-- The stable Littlewood–Richardson product formula. -/
theorem stableSchur_mul_lr (α : Nat.Partition m) (β : Nat.Partition j) :
    stableSymmetricMul ℂ m j (stableSchur ℂ α) (stableSchur ℂ β) =
      ∑ μ : Nat.Partition (m+j), lr μ α β • stableSchur ℂ μ := by
  refine stableSymmetricSubmodule_ext fun d => Subtype.ext ?_
  simp only [coe_stableSymmetricProj_stableSymmetricMul, map_sum, map_nsmul, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, coe_stableSymmetricProj_stableSchur, schurPoly]
  rw [← map_mul, diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau]
  rw [card_ofPartition, card_ofPartition]
  simp only [map_sum, map_nsmul, lr]

/-- The Schur coordinate of the product is the tableau count. -/
theorem lr_eq_schur (μ : Nat.Partition (m+j)) (α : Nat.Partition m) (β : Nat.Partition j) :
    (lr μ α β : ℂ) = (stableSchurBasis ℂ (m+j)).repr
      (stableSymmetricMul ℂ m j (stableSchur ℂ α) (stableSchur ℂ β)) μ := by
  rw [stableSchur_mul_lr]
  simp only [← Nat.cast_smul_eq_nsmul ℂ, map_sum, map_smul, ← stableSchurBasis_apply,
    Module.Basis.repr_self, Finsupp.smul_single_one, Finsupp.finsetSum_apply]
  classical
  simp [Finsupp.single_apply]

/-- Stable Frobenius characteristic is multiplicative for induction products. -/
theorem stableFrobenius_inductionProduct (f : ClassFunction ℂ (Perm (Fin m)))
    (g : ClassFunction ℂ (Perm (Fin j))) :
    stableFrobeniusCharacteristic (m+j) (inductionProduct f g) =
      stableSymmetricMul ℂ m j (stableFrobeniusCharacteristic m f)
        (stableFrobeniusCharacteristic j g) := by
  refine stableSymmetricProj_injective le_rfl (Subtype.ext ?_)
  rw [coe_stableSymmetricProj_stableSymmetricMul,
    stableSymmetricProj_stableFrobeniusCharacteristic le_rfl,
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_right m j),
    stableSymmetricProj_stableFrobeniusCharacteristic (Nat.le_add_left j m),
    frobeniusCharacteristic_inductionProduct]

private theorem pairing_ind_subgroup {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
    (S : Subgroup G) (e : H ≃* S) (f : ClassFunction ℂ H) (F : ClassFunction ℂ G) :
    characterPairing (S.indClassFunction (comap e.symm.toMonoidHom f)) F =
      characterPairing f (comap e.toMonoidHom (comap S.subtype F)) := by
  classical
  have hu : IsUnit (Nat.card G : ℂ) := (Nat.cast_ne_zero.mpr Nat.card_pos.ne').isUnit
  rw [characterPairing_ind hu, ← characterPairing_comap_mulEquiv e]
  have hc : comap e.toMonoidHom (comap e.symm.toMonoidHom f) = f := by
    ext p
    simp
  rw [show (e : H →* S) = e.toMonoidHom from rfl, hc]

/-- Two-block Frobenius reciprocity, with the restriction on the actual product group. -/
theorem pairing_inductionProduct (f : ClassFunction ℂ (Perm (Fin m)))
    (g : ClassFunction ℂ (Perm (Fin j))) (F : ClassFunction ℂ (Perm (Fin (m+j)))) :
    characterPairing (inductionProduct f g) F =
      characterPairing (externalProduct f g) (comap (Perm.finSumPermHom m j) F) := by
  exact pairing_ind_subgroup _ (Perm.finSumPermEquivRange m j) _ _

/-- The complex Specht character as a class function. -/
abbrev spechtClass (μ : Nat.Partition n) := ofCharacter (spechtModuleℂ μ).ρ

theorem spechtClass_apply (μ : Nat.Partition n) (g : Perm (Fin n)) :
    (spechtClass μ).val g = (spechtChar μ g : ℂ) := by
  rw [spechtClass, ofCharacter_apply, FDRep.character_ρ, character_spechtModuleℂ_intCast]

/-- The Littlewood–Richardson multiplicity in a two-block restriction. -/
theorem lr_eq_pairing (μ : Nat.Partition (m+j)) (α : Nat.Partition m) (β : Nat.Partition j) :
    (lr μ α β : ℂ) = characterPairing (externalProduct (spechtClass α) (spechtClass β))
      (comap (Perm.finSumPermHom m j) (spechtClass μ)) := by
  rw [← pairing_inductionProduct, characterPairing_symm, spechtClass, spechtClass, spechtClass,
    ← stableSchurBasis_repr_stableFrobeniusCharacteristic, stableFrobenius_inductionProduct,
    stableFrobeniusCharacteristic_spechtCharacter, stableFrobeniusCharacteristic_spechtCharacter,
    lr_eq_schur]

end HookLean.Young
