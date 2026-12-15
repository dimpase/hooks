import HookMathlib.YoungCycles

/-!
# The cycle sum of a signed Young character

We use the fixed-coloring formula and work over any commutative ring. Within
each coloring the sum factors into independent sums over its blocks. The
number of colorings then supplies the multinomial factor. This gives the
induction-product calculation in a form which also handles empty blocks.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]

private def relabel (r : I → ℕ) (x : Perm (Fin n)) : Perm (Coloring n r) := by
  refine (x.symm.arrowCongr (Equiv.refl I)).subtypeEquiv ?_
  intro f
  change (∀ i, Fintype.card (Fiber f i) = r i) ↔
    ∀ i, Fintype.card (Fiber (f ∘ x) i) = r i
  apply forall_congr'
  intro i
  have e : Fiber (f ∘ x) i ≃ Fiber f i := subtypeEquivOfSubtype (p := fun y => f y = i) x
  rw [Fintype.card_congr e]

theorem weight_conj (f : Fin n → I) (s : I → Bool) (g x : Perm (Fin n)) :
    weight f s (x * g * x⁻¹) = weight (f ∘ x) s g := by
  have iff_fixed : (∀ y, f ((x * g * x⁻¹) y) = f y) ↔
      ∀ y, (f ∘ x) (g y) = (f ∘ x) y := by
    constructor
    · intro h y
      simpa using h (x y)
    · intro h y
      obtain ⟨z, rfl⟩ := x.surjective y
      simpa using h z
  by_cases h : ∀ y, f ((x * g * x⁻¹) y) = f y
  · have h' := iff_fixed.mp h
    rw [weight, weight, dite_eq_left h, dite_eq_left h']
    refine Finset.prod_congr rfl fun i _ => ?_
    let e : Fiber (f ∘ x) i ≃ Fiber f i := subtypeEquivOfSubtype (p := fun y => f y = i) x
    have he : fiberPerm f (x * g * x⁻¹) h i = e.permCongr (fiberPerm (f ∘ x) g h' i) := by
      apply Equiv.ext
      intro y
      apply Subtype.ext
      rfl
    rw [he, Perm.sign_permCongr]
  · rw [weight, weight, dite_eq_right h, dite_eq_right (mt iff_fixed.mpr h)]

theorem youngChar_conj (s : I → Bool) (r : I → ℕ) (g x : Perm (Fin n)) :
    youngChar s r (x * g * x⁻¹) = youngChar s r g := by
  unfold youngChar
  refine Eq.trans ?_ (Equiv.sum_comp (relabel r x) fun f => weight f.val s g)
  exact Finset.sum_congr rfl fun f _ => weight_conj f.val s g x

variable {R : Type*} [CommRing R]

/-- Contribution of one permutation, with a weight `P j` on every cycle
of length `j`. -/
def cycleProduct (P : ℕ → R) {A : Type} [Fintype A] [DecidableEq A] (g : Perm A) : R :=
  (g.partition.parts.map P).prod

theorem cycleProduct_fibers (P : ℕ → R) (f : Fin n → I) (g : Perm (Fin n))
    (h : ∀ x, f (g x) = f x) :
    cycleProduct P g = ∏ i, cycleProduct P (fiberPerm f g h i) := by
  unfold cycleProduct
  rw [partition_fibers f g h]
  change (Multiset.mapAddMonoidHom P (∑ i, _)).prod = _
  rw [map_sum, Multiset.prod_sum]
  rfl

/-- The cycle sum in a single block, for either the sign or trivial character. -/
def blockSum (P : ℕ → R) (s : Bool) (m : ℕ) : R :=
  ∑ g : Perm (Fin m), (if s then ((Perm.sign g : ℤ) : R) else 1) * cycleProduct P g

private theorem blockSum_eq (P : ℕ → R) (s : Bool) {m : ℕ} {A : Type}
    [Fintype A] [DecidableEq A] (hc : Fintype.card A = m) :
    (∑ g : Perm A, (if s then ((Perm.sign g : ℤ) : R) else 1) * cycleProduct P g) =
      blockSum P s m := by
  let e := Fintype.equivFinOfCardEq hc
  unfold blockSum
  rw [← e.permCongr.sum_comp]
  simp only [Perm.sign_permCongr, cycleProduct, partition_transport]

private theorem sum_coloring (P : ℕ → R) (s : I → Bool) (r : I → ℕ) (f : Coloring n r) :
    ∑ g : Perm (Fin n), (weight f.val s g : R) * cycleProduct P g =
      ∏ i, blockSum P (s i) (r i) := by
  let F := fun (i : I) (g : Perm (Fiber f.val i)) =>
    (if s i then ((Perm.sign g : ℤ) : R) else 1) * cycleProduct P g
  have hb (i : I) : blockSum P (s i) (r i) = ∑ g, F i g :=
    (blockSum_eq P (s i) (f.property i)).symm
  simp only [hb, Fintype.prod_sum]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun g : Perm (Fin n) => ∀ x, f.val (g x) = f.val x),
    ← (fiberPermEquiv f.val).sum_comp]
  have hz : ∀ g : {g : Perm (Fin n) // ¬∀ x, f.val (g x) = f.val x},
      (weight f.val s g.val : R) * cycleProduct P g.val = 0 := by
    intro g
    rw [weight, dite_eq_right g.property, Int.cast_zero, zero_mul]
  rw [Finset.sum_eq_zero (fun g _ => hz g), add_zero]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [weight, dite_eq_left g.property, Int.cast_prod, cycleProduct_fibers P f.val _ g.property]
  simp only [F, Finset.prod_mul_distrib, apply_ite Int.cast, Int.cast_one]
  rfl

/-- If the signed and unsigned single-block sums give `m! H(s,m)`, then
the characteristic of a signed Young character is a product of the `H`s.
The common denominator is cleared, so no division is needed here. -/
theorem youngChar_cycle_sum (P : ℕ → R) (H : Bool → ℕ → R)
    (hH : ∀ b m, blockSum P b m = (m.factorial : R) * H b m)
    (s : I → Bool) (r : I → ℕ) (hr : ∑ i, r i = n) :
    ∑ g : Perm (Fin n), (youngChar s r g : R) * cycleProduct P g =
      (n.factorial : R) * ∏ i, H (s i) (r i) := by
  simp only [youngChar, Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [sum_coloring, hH, Finset.prod_mul_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, ← Nat.cast_prod, ← Nat.cast_mul, card_coloring_mul n r hr]

end HookLean.Young
