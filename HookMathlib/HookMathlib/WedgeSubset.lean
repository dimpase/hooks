import HookMathlib.YoungDefs
import HookMathlib.MatrixDefs
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.GroupTheory.Perm.Sign

/-!
# Wedge coordinates and fixed subsets

A coordinate wedge corresponds to an ordered partition into a plain
block and a marked block. The increasing enumeration of the latter
identifies the nonzero diagonal minors with permutation determinants.
-/

noncomputable section
namespace HookLean.Young
open Equiv Set.powersetCard

variable {n j : ℕ}

private def sliceColor (s : Set.powersetCard (Fin n) j) : Coloring n (Hooks.sliceSizes n j) := by
  let c := fun i => decide (i ∈ s.val)
  have h : Fintype.card (Fiber c true) = j := by
    rw [Fintype.card_subtype]
    simp [c]
  refine ⟨c,?_⟩
  rintro (_ | _)
  · have hf : Fintype.card (Fiber c false) = Fintype.card {x // ¬c x = true} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [hf, Fintype.card_subtype_compl, Fintype.card_fin, h]
    rfl
  · exact h

def sliceEquiv (n j : ℕ) : Set.powersetCard (Fin n) j ≃ Coloring n (Hooks.sliceSizes n j) where
  toFun := sliceColor
  invFun f := ⟨_, (Fintype.card_subtype (fun i => f.val i = true)).symm.trans (f.prop true)⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    simp [sliceColor]
  right_inv f := by
    apply Subtype.ext
    funext i
    simp [sliceColor]

theorem sliceEquiv_mem (s : Set.powersetCard (Fin n) j) (x : Fin n) :
    (sliceEquiv n j s).val x = true ↔ x ∈ s := by
  simp [sliceEquiv, sliceColor, mem_coe_iff]

/-- Increasing enumeration of the marked block. -/
def sliceOrder (s : Set.powersetCard (Fin n) j) : Fin j ≃ Fiber (sliceEquiv n j s).val true := by
  let e := ofFinEmbEquiv.symm s
  have h (x : Fin n) : (sliceEquiv n j s).val x = true ↔ x ∈ Set.range e :=
    (sliceEquiv_mem s x).trans (mem_range_ofFinEmbEquiv_symm_iff_mem s x).symm
  refine Equiv.ofBijective (fun i => ⟨e i,(h _).mpr ⟨i,rfl⟩⟩) ⟨?_,?_⟩
  · intro i k he
    have hh := congrArg Subtype.val he
    exact e.injective hh
  · rintro ⟨x,hx⟩
    obtain ⟨i,hi⟩ := (h x).mp hx
    exact ⟨i,Subtype.ext hi⟩

theorem sliceOrder_val (s : Set.powersetCard (Fin n) j) (i : Fin j) :
    (sliceOrder s i).val = ofFinEmbEquiv.symm s i := rfl

/-- If a permutation does not fix a two-colouring it must move at least
one member of the marked block out of that block. -/
theorem exits_marked (f : Fin n → Bool) (g : Perm (Fin n)) (h : ¬∀ x, f (g x) = f x) :
    ∃ x, f x = true ∧ f (g x) ≠ true := by
  by_contra! he
  let m : Fiber f true → Fiber f true := fun x => ⟨g x.val,he x.val x.prop⟩
  have hm : Function.Surjective m := Finite.surjective_of_injective
    (fun _ _ eq => Subtype.ext <| g.injective <| congrArg Subtype.val eq)
  apply h
  intro x
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun hx => ?_,he x⟩
  obtain ⟨y,hy⟩ := hm ⟨g x,hx⟩
  have : y.val = x := g.injective (congrArg Subtype.val hy)
  exact this ▸ y.prop

end HookLean.Young
