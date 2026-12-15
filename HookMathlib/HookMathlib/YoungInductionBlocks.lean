import HookMathlib.YoungCharacter
import Mathlib.GroupTheory.Coset.Basic

/-!
# The Young subgroup and its block character

The permutations fixing a coloring form a subgroup. Restriction to the
fibers, followed by numbering each fiber, identifies it with the direct
product of symmetric groups in the definition of the signed Young module.
The left cosets correspond to ordered block partitions of the same sizes.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {I : Type} {n : ℕ} {r : I → ℕ}

/-- The subgroup preserving every block. -/
def youngSubgroup (f : Fin n → I) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x, f (g x) = f x}
  one_mem' _ := rfl
  mul_mem' {g h} hg hh x := (hg (h x)).trans (hh x)
  inv_mem' {g} hg x := by simpa using (hg (g⁻¹ x)).symm

theorem mem_youngSubgroup (f : Fin n → I) (g : Perm (Fin n)) :
    g ∈ youngSubgroup f ↔ ∀ x, f (g x) = f x := Iff.rfl

/-- The decomposition into arbitrary permutations on each of the fibers. -/
def youngRestrictions (f : Fin n → I) :
    youngSubgroup f ≃* ((i : I) → Perm (Fiber f i)) where
  toEquiv := fiberPermEquiv f
  map_mul' g h := by
    funext i
    apply Equiv.ext
    intro x
    apply Subtype.ext
    rfl

variable [DecidableEq I]

/-- Number the points within each block to use the standard models of
the groups `S_{r i}`. This also works for empty blocks. -/
def youngIso (f : Coloring n r) :
    youngSubgroup f.val ≃* ((i : I) → Perm (Fin (r i))) :=
  (youngRestrictions f.val).trans (MulEquiv.piCongrRight fun i =>
    (Fintype.equivFinOfCardEq (f.property i)).permCongrHom)

theorem youngIso_sign (f : Coloring n r) (g : youngSubgroup f.val) (i : I) :
    Perm.sign (youngIso f g i) = Perm.sign (fiberPerm f.val g.val g.property i) :=
  Perm.sign_permCongr (Fintype.equivFinOfCardEq (f.property i)) _

private def moveColoring (f : Coloring n r) (x : Perm (Fin n)) : Coloring n r :=
  ⟨f.val ∘ (x⁻¹ : Perm (Fin n)), fun i =>
    let e : Fiber (f.val ∘ (x⁻¹ : Perm (Fin n))) i ≃ Fiber f.val i :=
      subtypeEquivOfSubtype (p := fun y => f.val y = i) x⁻¹
    (Fintype.card_congr e).trans (f.property i)⟩

private theorem moveColoring_eq (f : Coloring n r) (x y : Perm (Fin n)) :
    moveColoring f x = moveColoring f y ↔
      (x : Perm (Fin n) ⧸ youngSubgroup f.val) = y := by
  rw [QuotientGroup.eq, Subtype.ext_iff, funext_iff]
  change (∀ z, f.val (x⁻¹ z) = f.val (y⁻¹ z)) ↔ ∀ z, f.val (x⁻¹ (y z)) = f.val z
  constructor
  · intro h z; simpa using h (y z)
  · intro h z; simpa using h (y⁻¹ z)

private theorem moveColoring_surjective (f : Coloring n r) :
    Function.Surjective (moveColoring f) := by
  intro t
  let x : Perm (Fin n) := (labelBlocks f).trans (labelBlocks t).symm
  refine ⟨x, Subtype.ext (funext fun z => ?_)⟩
  change f.val ((labelBlocks f).symm (labelBlocks t z)) = t.val z
  rw [← labelBlocks_fst f, apply_symm_apply, labelBlocks_fst]

/-- The left cosets index ordered partitions of the chosen block sizes. -/
def cosetColoringEquiv (f : Coloring n r) :
    (Perm (Fin n) ⧸ youngSubgroup f.val) ≃ Coloring n r := by
  refine Equiv.ofBijective (fun q => moveColoring f q.out) ⟨?_,?_⟩
  · intro u v h
    exact (QuotientGroup.out_eq' u).symm.trans
      (((moveColoring_eq f _ _).mp h).trans (QuotientGroup.out_eq' v))
  · intro t
    obtain ⟨x,rfl⟩ := moveColoring_surjective f t
    exact ⟨x, (moveColoring_eq f _ _).mpr (QuotientGroup.out_eq' _)⟩

theorem cosetColoringEquiv_apply (f : Coloring n r) (q : Perm (Fin n) ⧸ youngSubgroup f.val) :
    (cosetColoringEquiv f q).val = f.val ∘ (q.out⁻¹ : Perm (Fin n)) := rfl

variable [Fintype I]

/-- The external product of trivial and sign characters. -/
def blockSign (s : I → Bool) (r : I → ℕ) :
    ((i : I) → Perm (Fin (r i))) →* ℤˣ where
  toFun g := ∏ i, if s i then Perm.sign (g i) else 1
  map_one' := by simp
  map_mul' g h := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases s i <;> simp

/-- The character on the Young subgroup whose induction defines the
signed Young permutation module. -/
def youngLine (K : Type*) [Field K] (s : I → Bool) (f : Coloring n r) :
    youngSubgroup f.val →* Kˣ :=
  (Units.map (Int.castRingHom K : ℤ →* K)).comp
    ((blockSign s r).comp (youngIso f).toMonoidHom)

theorem youngLine_apply (K : Type*) [Field K] (s : I → Bool) (f : Coloring n r)
    (g : youngSubgroup f.val) :
    (youngLine K s f g : K) = (weight f.val s g.val : K) := by
  have h : ∀ x, f.val (g.val x) = f.val x := g.property
  rw [weight, dite_eq_left h]
  change (((∏ i, if s i then Perm.sign (youngIso f g i) else 1 : ℤˣ) : ℤ) : K) = _
  rw [Units.coe_prod]
  apply congrArg (Int.cast : ℤ → K)
  exact Finset.prod_congr rfl fun i _ => by cases s i <;> simp [youngIso_sign]

/-- A coloring exists for every margin of total size `n`. -/
def coloringOfSum (r : I → ℕ) (hr : ∑ i, r i = n) : Coloring n r :=
  forgetLabels (Fintype.equivFinOfCardEq (by simp [hr])).symm

end HookLean.Young
