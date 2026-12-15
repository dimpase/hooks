import HookMathlib.YoungInductionBlocks
import TauCeti.RepresentationTheory.Induction.LinearCharacter

/-!
# The fixed-coloring sum is the induced character

Induce the product of sign and trivial lines on the blocks. Tau Ceti's
coset trace formula needs no division, so the result holds over every
field, including the complex numbers. Switching from a coset to its
coloring turns the summand into the signed weight used for orbit counting.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ} {r : I → ℕ}
  (K : Type*) [Field K] (s : I → Bool) (f : Coloring n r)

/-- The module `X_R` for chosen blocks and markings. -/
def signedYoung : FDRep K (Perm (Fin n)) :=
  TauCeti.indFDRep (FDRep.ofLinearCharacter (youngLine K s f))

theorem signedYoung_finrank :
    Module.finrank K (signedYoung K s f) = Fintype.card (Coloring n r) := by
  rw [signedYoung, TauCeti.finrank_indFDRep_ofLinearCharacter, Subgroup.index_eq_card,
    Nat.card_congr (cosetColoringEquiv f), Nat.card_eq_fintype_card]

theorem signedYoung_character (g : Perm (Fin n)) :
    (signedYoung K s f).character g = (youngChar s r g : K) := by
  classical
  let := Fintype.ofFinite (Perm (Fin n) ⧸ youngSubgroup f.val)
  rw [signedYoung, TauCeti.character_indFDRep_sum_quotient, youngChar, Int.cast_sum]
  refine Fintype.sum_equiv (cosetColoringEquiv f) _ _ fun q => ?_
  rw [cosetColoringEquiv_apply, ← weight_conj, inv_inv]
  split
  next h =>
    rw [FDRep.char_ofLinearCharacter, youngLine_apply]
  next h =>
    rw [weight, dite_eq_right (mt (mem_youngSubgroup f.val _).mpr h), Int.cast_zero]

/-- Identify the sum with the character of Mathlib's induced representation. -/
theorem youngChar_eq_ind (g : Perm (Fin n)) :
    (youngChar s r g : K) =
      (Representation.ind (youngSubgroup f.val).subtype
        (Representation.ofLinearCharacter (youngLine K s f))).character g := by
  rw [← signedYoung_character K s f, signedYoung, TauCeti.character_indFDRep,
    FDRep.ofLinearCharacter_def]
  rfl

/-- The trace statement with no choice of initial coloring required. -/
theorem youngChar_eq_trace (r : I → ℕ) (hr : ∑ i, r i = n) (g : Perm (Fin n)) :
    (youngChar s r g : K) = LinearMap.trace K (signedYoung K s (coloringOfSum r hr))
      ((signedYoung K s (coloringOfSum r hr)).ρ g) :=
  (signedYoung_character K s (coloringOfSum r hr) g).symm

end HookLean.Young
