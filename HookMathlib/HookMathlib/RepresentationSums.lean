import HookMathlib.YoungTensor
import HookMathlib.RestrictionMargins
import HookMathlib.RestrictionBlocks
import HookMathlib.Kronecker
import TauCeti.RepresentationTheory.Tensor.External

/-!
# Intertwining spaces and the two-block restriction

The matrix count, the array count and the Littlewood–Richardson rule
can all be read as dimensions of actual Hom spaces. We also give the
decomposition of the restricted complex Specht module.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti ClassFunction
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {m j n : ℕ} {r : I → ℕ} {v : J → ℕ} {w : K → ℕ}

theorem signedYoung_class (s : I → Bool) (f : Coloring n r) :
    ofCharacter (signedYoung ℂ s f).ρ = youngClass n s r := by
  ext g
  rw [ofCharacter_apply, FDRep.character_ρ, signedYoung_character, youngClass_apply]

/-- The cap-one matrix count of Section 2.3. -/
theorem signedYoung_hom (s : I → Bool) (t : J → Bool)
    (f : Coloring n r) (g : Coloring n v) :
    Module.finrank ℂ (Representation.IntertwiningMap (signedYoung ℂ t g).ρ (signedYoung ℂ s f).ρ) =
      Nat.card (Table s t r v Finset.univ) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin n))).ne')
  apply Nat.cast_injective (R := ℂ)
  rw [← characterPairing_ofCharacter_eq_finrank, signedYoung_class, signedYoung_class,
    young_pairing_table s t r v (coloring_total f)]

/-- Before expanding the three Specht modules, a single triple of signed
Young modules contributes exactly the number of admissible arrays. -/
theorem signedYoung_multiplicity (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (f : Coloring n r) (g : Coloring n v) (h : Coloring n w) :
    Symmetric.multiplicity (signedYoung ℂ s f).ρ (signedYoung ℂ t g).ρ (signedYoung ℂ u h).ρ =
      count n s t u r v w := by
  have hn : (Nat.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  apply Nat.cast_injective (R := ℂ)
  rw [Symmetric.multiplicity, ← Representation.card_inv_mul_sum_char_mul_char_eq_finrank,
    Representation.char_tensor]
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, Nat.card_perm, Nat.card_fin, ← signedYoung_orbit_count ℂ s t u f g h]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.mul_apply, FDRep.character_ρ, signedYoung_character]
  have he := eq_of_isConj (youngClass n u w)
    (show IsConj a⁻¹ a from Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv a))
  rw [youngClass_apply, youngClass_apply] at he
  rw [he]

abbrev restricted (μ : Nat.Partition (m+j)) :=
  (spechtModuleℂ μ).ρ.comp (Perm.finSumPermHom m j)

abbrev spechtExternal (α : Nat.Partition m) (β : Nat.Partition j) :=
  Representation.externalTensor (spechtModuleℂ α).ρ (spechtModuleℂ β).ρ

theorem restricted_class (μ : Nat.Partition (m+j)) :
    ofCharacter (restricted μ) = comap (Perm.finSumPermHom m j) (spechtClass μ) := by
  ext g
  rfl

theorem external_class (α : Nat.Partition m) (β : Nat.Partition j) :
    ofCharacter (spechtExternal α β) = externalProduct (spechtClass α) (spechtClass β) := by
  ext g
  rw [ofCharacter_apply, spechtExternal, Representation.char_externalTensor]
  rfl

theorem lr_eq_finrank (μ : Nat.Partition (m+j)) (α : Nat.Partition m) (β : Nat.Partition j) :
    lr μ α β = Module.finrank ℂ ((spechtExternal α β).IntertwiningMap (restricted μ)) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin m) × Perm (Fin j))).ne')
  apply Nat.cast_injective (R := ℂ)
  rw [lr_eq_pairing, characterPairing_symm, ← external_class, ← restricted_class,
    characterPairing_ofCharacter_eq_finrank]

/-- The two-block Littlewood–Richardson decomposition, one summand per
tableau of the given shape and content. -/
theorem restricted_equiv (μ : Nat.Partition (m+j)) :
    Nonempty (Representation.Equiv (restricted μ)
      (Representation.directSum fun i : Σ α : Nat.Partition m, Σ β : Nat.Partition j,
        Fin (lr μ α β) => spechtExternal i.1 i.2.1)) := by
  apply Representation.nonempty_equiv_of_character_eq
  funext g
  rw [Representation.char_directSum, Fintype.sum_sigma]
  have he := congrArg (fun f => f.val g) ((restricted_class μ).trans (specht_restriction μ))
  simp only [ofCharacter_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro α _
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro β _
  change _ = ∑ _ : Fin (lr μ α β), (spechtExternal α β).character g
  rw [← external_class, ofCharacter_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end HookLean.Young
