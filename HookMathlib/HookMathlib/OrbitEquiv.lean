import HookMathlib.YoungDefs

/-!
# Counting colorings with given block sizes

Label each point in its own fiber. A labeled coloring is precisely a
bijection from the points onto the disjoint union of the label sets.
This proves the orbit and stabilizer count, including empty blocks.
-/

noncomputable section
namespace HookLean.Young

open Equiv
variable {I : Type} {n : ℕ} {r : I → ℕ}

/-- The stabilizer of a coloring acts separately on each block. -/
def fiberPermEquiv (f : Fin n → I) :
    {g : Perm (Fin n) // ∀ x, f (g x) = f x} ≃ ((i : I) → Perm (Fiber f i)) where
  toFun g := fiberPerm f g.val g.property
  invFun p := ⟨Equiv.ofFiberEquiv p, Equiv.ofFiberEquiv_map p⟩
  left_inv g := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv p := by
    funext i
    apply Equiv.ext
    rintro ⟨x, hx⟩
    subst i
    rfl

variable [DecidableEq I]

/-- An arbitrary numbering of each block of a coloring. -/
def labelBlocks (f : Coloring n r) : Fin n ≃ Σ i, Fin (r i) :=
  (sigmaFiberEquiv f.val).symm.trans
    (sigmaCongrRight fun i => Fintype.equivFinOfCardEq (f.property i))

theorem labelBlocks_fst (f : Coloring n r) (x : Fin n) :
    (labelBlocks f x).1 = f.val x := rfl

/-- Forget the numbering, keeping only the colors. -/
def forgetLabels (e : Fin n ≃ Σ i, Fin (r i)) : Coloring n r :=
  ⟨fun x => (e x).1, fun i => by
    let q : Fiber (fun x => (e x).1) i ≃ Fin (r i) :=
      (subtypeEquivOfSubtype (p := fun z => z.1 = i) e).trans (sigmaSubtype i)
    exact (Fintype.card_congr q).trans (Fintype.card_fin _)⟩

/-- All labelings of the given coloring are obtained by permutations
inside its blocks. -/
def blockLabelings (f : Coloring n r) :
    {g : Perm (Fin n) // ∀ x, f.val (g x) = f.val x} ≃
      {e : Fin n ≃ Σ i, Fin (r i) // forgetLabels e = f} := by
  refine (equivCongr (Equiv.refl (Fin n)) (labelBlocks f)).subtypeEquiv ?_
  intro g
  rw [Subtype.ext_iff, funext_iff]
  rfl

/-- Labeled colorings are in bijection with orderings of all points. -/
def labeledColoringEquiv (n : ℕ) (r : I → ℕ) :
    (Σ f : Coloring n r, {g : Perm (Fin n) // ∀ x, f.val (g x) = f.val x}) ≃
      (Fin n ≃ Σ i, Fin (r i)) :=
  (sigmaCongrRight blockLabelings).trans (sigmaFiberEquiv forgetLabels)

variable [Fintype I]

theorem card_stabilizer (f : Fin n → I) :
    Fintype.card {g : Perm (Fin n) // ∀ x, f (g x) = f x} =
      ∏ i, (Fintype.card (Fiber f i)).factorial := by
  rw [Fintype.card_congr (fiberPermEquiv f), Fintype.card_pi]
  simp only [Fintype.card_perm]

/-- Multiplying the number of colorings by the order of their common
stabilizer gives the order of the symmetric group. -/
theorem card_coloring_mul (n : ℕ) (r : I → ℕ) (hr : ∑ i, r i = n) :
    Fintype.card (Coloring n r) * (∏ i, (r i).factorial) = n.factorial := by
  let e : Fin n ≃ Σ i, Fin (r i) := (Fintype.equivFinOfCardEq (by simp [hr])).symm
  have h := Fintype.card_congr (labeledColoringEquiv n r)
  rw [Fintype.card_equiv e, Fintype.card_fin, Fintype.card_sigma] at h
  refine Eq.trans ?_ h
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f _
  rw [card_stabilizer]
  simp only [f.property]

end HookLean.Young
