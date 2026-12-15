import HookMathlib.Correctness
import HookMathlib.MarginLists

/-!
# Proposition 3.1 with the three lists of the paper

Each list retains its determinant permutation and its allowed sign
block sizes. The sum below is over these three finite types. An
equivalent sum is indexed by individual arrays with their three lists.
-/

noncomputable section
namespace HookLean.Young
open Equiv Paired TauCeti
open scoped Classical

variable {n : ℕ} {μ ν ξ : Nat.Partition n}

/-- Signed array formula with exactly one factor ε per list. -/
theorem signed_array_lists (μ ν ξ : Nat.Partition n) :
    (kronecker μ ν ξ : ℤ) =
      ∑ R : MarginList μ, ∑ S : MarginList ν, ∑ T : MarginList ξ,
        epsilon R * epsilon S * epsilon T * (arrayNumber R S T : ℤ) := by
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum]
  simp only [specht_list_integer]
  rw [sum_choices_mul (G := Perm (Fin n)) (epsilon (μ := μ)) (epsilon (μ := ν))
    (epsilon (μ := ξ)) (fun R => youngChar Prod.snd (margins R))
      (fun S => youngChar Prod.snd (margins S)) (fun T => youngChar Prod.snd (margins T))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun R _ => Finset.sum_congr rfl fun S _ =>
    Finset.sum_congr rfl fun T _ => ?_
  rw [← Finset.mul_sum, signed_orbit_count _ _ _ _ _ _ _ (margins_sum R), arrayNumber, mul_left_comm]

/-- The executable order gives the same signed sum, including all
multiplicities, as the three independent lists of the paper. -/
theorem arraySum_lists (μ ν ξ : Nat.Partition n) :
    arraySum (axis μ) (axis ν) (axis ξ) n =
      ∑ R : MarginList μ, ∑ S : MarginList ν, ∑ T : MarginList ξ,
        epsilon R * epsilon S * epsilon T * (arrayNumber R S T : ℤ) :=
  (signed_array_formula μ ν ξ).symm.trans (signed_array_lists μ ν ξ)

/-- An array with the three specified margins and sign-cell capacities. -/
abbrev ArrayFor (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :=
  Subtype (Admissible (n := n) Prod.snd Prod.snd Prod.snd (margins R) (margins S) (margins T))

abbrev ListedArrays (μ ν ξ : Nat.Partition n) :=
  Σ R : MarginList μ, Σ S : MarginList ν, Σ T : MarginList ξ, ArrayFor R S T

def listWeight (x : ListedArrays μ ν ξ) : ℤ :=
  epsilon x.1 * epsilon x.2.1 * epsilon x.2.2.1

instance arraysFinite (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :
    Fintype (ArrayFor R S T) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

theorem arrayNumber_card (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :
    arrayNumber R S T = Fintype.card (ArrayFor R S T) := by
  rw [← Nat.card_eq_fintype_card]
  exact Arrays.count_eq_card ..

theorem sum_listWeight (μ ν ξ : Nat.Partition n) :
    (kronecker μ ν ξ : ℤ) = ∑ x : ListedArrays μ ν ξ, listWeight x := by
  rw [signed_array_lists]
  rw [Fintype.sum_sigma listWeight]
  refine Finset.sum_congr rfl fun R _ => ?_
  conv => rhs; rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun S _ => ?_
  conv => rhs; rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [listWeight, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, arrayNumber_card]
  rw [mul_comm]

end HookLean.Young
