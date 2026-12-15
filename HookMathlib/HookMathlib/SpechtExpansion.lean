import HookMathlib.Expansion
import HookMathlib.SignedCount
import HookMathlib.YoungFrobenius

/-!
# Signed Young expansion of every Specht character

The Frobenius characteristic turns the signed coloring characters into
products of complete and elementary symmetric functions. Giambelli and
the hook expansion give precisely their signed sum, and injectivity
transports the identity back to the class functions on the group.
-/

noncomputable section
namespace HookLean.Young
open Equiv Paired TauCeti

variable {n : ℕ}

/-- Evaluation as an additive map, to distribute over both kinds of finite sums. -/
def atPerm (g : Perm (Fin n)) : ClassFunction ℂ (Perm (Fin n)) →+ ℂ where
  toFun f := f.val g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
theorem atPerm_specht (g : Perm (Fin n)) (μ : Nat.Partition n) :
    atPerm g (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) = (spechtChar μ g : ℂ) := by
  change (ClassFunction.ofCharacter _).val g = _
  rw [ClassFunction.ofCharacter_apply, FDRep.character_ρ, character_spechtModuleℂ_intCast]

@[simp]
theorem atPerm_young {I : Type} [Fintype I] [DecidableEq I]
    (g : Perm (Fin n)) (s : I → Bool) (r : I → ℕ) :
    atPerm g (youngClass n s r) = (youngChar s r g : ℂ) := rfl

/-- The signed Young sum as a class function, retaining all determinant terms. -/
def expandedClass (n : ℕ) (a : Axis) : ClassFunction ℂ (Perm (Fin n)) :=
  ((plans a).map fun p => ((-1 : ℤ) ^ p.1) •
    ∑ k : Choice p.2, hookSign p.2 k • youngClass n Prod.snd (margin p.2 k)).sum

theorem atPerm_expandedClass (g : Perm (Fin n)) (a : Axis) :
    atPerm g (expandedClass n a) = (expansion a g : ℂ) := by
  simp only [expandedClass, map_list_sum, List.map_map, Function.comp_def, map_zsmul,
    map_sum, atPerm_young, zsmul_eq_mul, expansion, hookExpansion, Int.cast_list_sum,
    Int.cast_mul, Int.cast_sum]

/-- The equality of virtual characters in the signed array formula. -/
theorem specht_eq_expandedClass (μ : Nat.Partition n) :
    ClassFunction.ofCharacter (spechtModuleℂ μ).ρ = expandedClass n (axis μ) := by
  apply ch_injective n
  rw [ch_specht, schur_eq_plans, expandedClass, map_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def, map_zsmul, map_sum, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ch_young _ _ ((sum_margin p.2 k).trans ((plan_size hp).trans (size_axis μ)))]

/-- The pointwise signed Young character expansion with integer values. -/
theorem specht_expansion (μ : Nat.Partition n) (g : Perm (Fin n)) :
    spechtChar μ g = expansion (axis μ) g := by
  apply Int.cast_injective (α := ℂ)
  rw [← atPerm_specht, specht_eq_expandedClass, atPerm_expandedClass]

end HookLean.Young
