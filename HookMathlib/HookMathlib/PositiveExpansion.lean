import HookMathlib.MarginLists
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.CharacterTable.Determined
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# A module isomorphism for the signed expansion

Move every negative summand to the Specht side. Character
determination gives an isomorphism between actual representations.
In particular the Specht module is a summand of the sum over the
positive lists. Repeated factors occur with their full multiplicity.
-/

noncomputable section
namespace HookLean.Young
open TauCeti Representation Equiv

variable {n : ℕ} {μ : Nat.Partition n}

theorem epsilon_cases (R : MarginList μ) : epsilon R = 1 ∨ epsilon R = -1 := by
  have he : hookSign (permuted μ R.1) R.2 = 1 ∨ hookSign (permuted μ R.1) R.2 = -1 :=
    neg_one_pow_eq_or ℤ _
  rcases Int.units_eq_one_or (Perm.sign R.1) with h | h <;> rcases he with e | e <;>
    simp [epsilon,h,e]

abbrev PositiveList (μ : Nat.Partition n) := {R : MarginList μ // epsilon R = 1}
abbrev NegativeList (μ : Nat.Partition n) := {R : MarginList μ // epsilon R ≠ 1}

theorem negative_epsilon (R : NegativeList μ) : epsilon R.val = -1 :=
  (epsilon_cases R.val).resolve_left R.property

theorem specht_positive (μ : Nat.Partition n) (g : Perm (Fin n)) :
    (spechtModuleℂ μ).character g +
      ∑ R : NegativeList μ, (listModule R.val).character g =
        ∑ R : PositiveList μ, (listModule R.val).character g := by
  rw [specht_lists, ← Fintype.sum_subtype_add_sum_subtype (fun R : MarginList μ => epsilon R = 1)]
  have hp (R : PositiveList μ) : epsilon R.val = 1 := R.property
  simp only [hp, negative_epsilon, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul,
    Finset.sum_neg_distrib, neg_add_cancel_right]

/-- The ordinary direct sum of the Specht module and all the negative
list modules is isomorphic to the direct sum of all positive ones. -/
theorem specht_list_equiv (μ : Nat.Partition n) :
    Nonempty (Representation.Equiv
      (Representation.prod (spechtModuleℂ μ).ρ
        (Representation.directSum fun R : NegativeList μ => (listModule R.val).ρ))
      (Representation.directSum fun R : PositiveList μ => (listModule R.val).ρ)) := by
  apply nonempty_equiv_of_character_eq
  funext g
  rw [char_prod, char_directSum, char_directSum]
  simpa only [FDRep.character_ρ] using specht_positive μ g

end HookLean.Young
