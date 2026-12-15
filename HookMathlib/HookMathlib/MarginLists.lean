import HookMathlib.ExpansionMatrix
import HookMathlib.YoungInductionExpansion

/-!
# The margin lists in Section 3

A list is indexed by an actual permutation of the diagonal boxes and
one integer in the closed interval from zero to the permuted leg at
each box. It determines both a sign and an induced module. This indexing
is independent of the order in which the executable generates its plans.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv TauCeti TauCeti.SymmetricFunction

variable {n : ℕ} {μ ν ξ : Nat.Partition n}

/-- Pair the arm at position i with the leg at position σ(i). -/
def permuted (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) : Axis :=
  List.ofFn fun i => ((coordinates μ).arm i, (coordinates μ).leg (σ i))

theorem permuted_length (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) :
    (permuted μ σ).length = rank μ := List.length_ofFn

theorem permuted_size (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) :
    size (permuted μ σ) = n := by
  rw [permuted, size, List.map_ofFn, List.sum_ofFn]
  apply Eq.trans _ (sum_coordinates μ)
  simp only [Function.comp_def, Finset.sum_add_distrib, Equiv.sum_comp σ (coordinates μ).leg]

/-- The two blocks in a pair have sizes (pᵢ+q_{σ(i)}+1-kᵢ, kᵢ).
The second is the sign block, which may have size zero. -/
abbrev MarginList (μ : Nat.Partition n) :=
  Σ σ : Perm (Fin (rank μ)), Choice (permuted μ σ)

def margins (R : MarginList μ) := margin (permuted μ R.1) R.2

def epsilon (R : MarginList μ) : ℤ :=
  (Perm.sign R.1 : ℤ) * hookSign (permuted μ R.1) R.2

theorem margins_sum (R : MarginList μ) : ∑ i, margins R i = n :=
  (sum_margin _ R.2).trans (permuted_size μ R.1)

/-- Exact number of summands before collecting equal characters. -/
theorem marginList_card (μ : Nat.Partition n) :
    Fintype.card (MarginList μ) =
      (rank μ).factorial * ∏ i, ((coordinates μ).leg i + 1) := by
  have h (σ : Perm (Fin (rank μ))) : Fintype.card (Choice (permuted μ σ)) =
      ∏ i, ((coordinates μ).leg i + 1) := by
    unfold Choice
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin, List.get_eq_getElem]
    rw [Fin.prod_univ_fun_getElem (permuted μ σ) (fun t => t.2 + 1), permuted,
      List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp σ (fun i => (coordinates μ).leg i + 1)
  unfold MarginList
  rw [Fintype.card_sigma]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_perm,
    Fintype.card_fin]

/-- X_R, induced from the product of trivial and sign lines. -/
def listModule (R : MarginList μ) : FDRep ℂ (Perm (Fin n)) :=
  signedYoung ℂ Prod.snd (coloringOfSum (margins R) (margins_sum R))

/-- The array count N(R,S,T) with the designated sign cells. -/
def arrayNumber (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) : ℕ :=
  count n Prod.snd Prod.snd Prod.snd (margins R) (margins S) (margins T)

/-- Schur expansion with one summand for each margin list. -/
theorem schur_lists (A : Type*) [CommRing A] (μ : Nat.Partition n) :
    (DirectSum.of _ n (stableSchur A μ) : SymmetricFunction A) =
      ∑ R : MarginList μ, (epsilon R : SymmetricFunction A) *
        ∏ i, if i.2 then elementarySymm A (margins R i) else completeSymm A (margins R i) := by
  rw [schur_eq_det, ← Matrix.det_transpose, Matrix.det_apply', Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := prod_hooks_eq_choices (hookSchur A) (completeSymm A) (elementarySymm A)
    (hookSchur_eq_sum A) (permuted μ σ)
  have he : ((permuted μ σ).map fun v => hookSchur A v.1 v.2).prod =
      ∏ i, hookSchur A ((coordinates μ).arm i) ((coordinates μ).leg (σ i)) := by
    rw [permuted, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [he] at h
  change _ * (∏ i, hookSchur A ((coordinates μ).arm i) ((coordinates μ).leg (σ i))) = _
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp only [epsilon, margins, Int.cast_mul, mul_assoc]

theorem specht_list_class (μ : Nat.Partition n) :
    ClassFunction.ofCharacter (spechtModuleℂ μ).ρ =
      ∑ R : MarginList μ, epsilon R • youngClass n Prod.snd (margins R) := by
  apply ch_injective n
  rw [ch_specht, schur_lists, map_sum]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [map_zsmul, zsmul_eq_mul, ch_young _ _ (margins_sum R)]
  rfl

theorem specht_list_integer (μ : Nat.Partition n) (g : Perm (Fin n)) :
    spechtChar μ g = ∑ R : MarginList μ, epsilon R * youngChar Prod.snd (margins R) g := by
  apply Int.cast_injective (α := ℂ)
  rw [← atPerm_specht, specht_list_class, map_sum]
  simp only [map_zsmul, atPerm_young, zsmul_eq_mul, Int.cast_sum, Int.cast_mul]

/-- Part A. The equality of complex characters for the actual modules. -/
theorem specht_lists (μ : Nat.Partition n) (g : Perm (Fin n)) :
    (spechtModuleℂ μ).character g =
      ∑ R : MarginList μ, (epsilon R : ℂ) * (listModule R).character g := by
  rw [character_spechtModuleℂ_intCast, specht_list_integer]
  simp only [listModule, signedYoung_character, Int.cast_sum, Int.cast_mul]

/-- Part B. Signed orbit counting in exactly the same indexing. -/
theorem list_orbit_count (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :
    (∑ g, (listModule R).character g * (listModule S).character g * (listModule T).character g) =
      (n.factorial : ℂ) * arrayNumber R S T :=
  signedYoung_orbit_count ℂ Prod.snd Prod.snd Prod.snd
    (coloringOfSum _ (margins_sum R)) (coloringOfSum _ (margins_sum S))
    (coloringOfSum _ (margins_sum T))

end HookLean.Young
