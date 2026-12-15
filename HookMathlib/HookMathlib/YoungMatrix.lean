import HookMathlib.Orbit
import HookMathlib.YoungInduction

/-!
# Pairwise intersections of ordered block partitions

Here all matrices with prescribed margins are allowed, with no sign
test. A matrix and a colouring of its cells specify the two block
partitions. The sign condition is imposed only when taking invariants.
-/

noncomputable section
namespace HookLean.Young
open Equiv
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

/-- Row and column sums before imposing any sign restrictions. -/
def TwoMargins (r : I → ℕ) (v : J → ℕ) (M : I × J → Fin (n+1)) : Prop :=
  (∀ i, ∑ j, (M (i,j)).val = r i) ∧ (∀ j, ∑ i, (M (i,j)).val = v j)

abbrev Intersections (n : ℕ) (r : I → ℕ) (v : J → ℕ) :=
  {M : I × J → Fin (n+1) // TwoMargins r v M}

variable {r : I → ℕ} {v : J → ℕ}

theorem matrix_total (M : Intersections n r v) (hr : ∑ i, r i = n) :
    ∑ p, (M.val p).val = n := by
  simp only [Fintype.sum_prod_type, M.property.1, hr]

variable [DecidableEq I] [DecidableEq J]

theorem coloring_total (f : Coloring n r) : ∑ i, r i = n := by
  have h := Fintype.card_congr (sigmaFiberEquiv f.val)
  simpa [Fintype.card_sigma, f.property] using h

theorem matrix_rows (f : Fin n → I × J) (i : I) :
    Fintype.card (Fiber (fun a => (f a).1) i) = ∑ j, (profile f (i,j)).val := by
  rw [profile_comp f Prod.fst i, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']

theorem matrix_cols (f : Fin n → I × J) (j : J) :
    Fintype.card (Fiber (fun a => (f a).2) j) = ∑ i, (profile f (i,j)).val := by
  rw [profile_comp f Prod.snd j, Fintype.sum_prod_type]
  simp only [Fintype.sum_ite_eq']

def intersectionMatrix (f : Coloring n r) (g : Coloring n v) : Intersections n r v :=
  ⟨profile (fun a => (f.val a, g.val a)), fun i => (matrix_rows _ i).symm.trans (f.property i),
    fun j => (matrix_cols _ j).symm.trans (g.property j)⟩

private def constraints (r : I → ℕ) (v : J → ℕ) (f : Fin n → I × J) : Prop :=
  (∀ i, Fintype.card (Fiber (fun a => (f a).1) i) = r i) ∧
  (∀ j, Fintype.card (Fiber (fun a => (f a).2) j) = v j)

private def splitPair (r : I → ℕ) (v : J → ℕ) :
    {f : Fin n → I × J // constraints r v f} ≃ Coloring n r × Coloring n v where
  toFun f := (⟨fun a => (f.val a).1, f.property.1⟩, ⟨fun a => (f.val a).2, f.property.2⟩)
  invFun x := ⟨fun a => (x.1.val a,x.2.val a), x.1.property, x.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def pairIntersectionEquiv (n : ℕ) (r : I → ℕ) (v : J → ℕ) :
    (Σ M : Intersections n r v, Coloring n (fun p => (M.val p).val)) ≃
      Coloring n r × Coloring n v := by
  refine Equiv.trans ?_ (splitPair r v)
  refine Equiv.trans ?_ (sigmaSubtypeFiberEquivSubtype profile
    (p := constraints r v) (q := TwoMargins r v) ?_)
  · refine sigmaCongrRight fun _ => subtypeEquivRight fun _ => ?_
    rw [funext_iff]
    simp only [Fin.ext_iff, profile]
  · intro f
    simp only [constraints, TwoMargins, matrix_rows, matrix_cols]

theorem pairIntersection_matrix (M : Intersections n r v)
    (f : Coloring n (fun p => (M.val p).val)) :
    let y := pairIntersectionEquiv n r v ⟨M,f⟩
    intersectionMatrix y.1 y.2 = M := by
  apply Subtype.ext
  funext p
  exact Fin.ext (f.property p)

/-- The product character, grouped by the intersection matrix. Signs
multiply on a cell, hence the exclusive or in the refined marking. -/
theorem youngChar_pair (s : I → Bool) (t : J → Bool) (r : I → ℕ) (v : J → ℕ)
    (g : Perm (Fin n)) :
    youngChar s r g * youngChar t v g =
      ∑ M : Intersections n r v, youngChar (fun p => s p.1 ^^ t p.2)
        (fun p => (M.val p).val) g := by
  unfold youngChar
  rw [← Fintype.sum_sigma']
  symm
  let w (x : Coloring n r × Coloring n v) := weight x.1.val s g * weight x.2.val t g
  refine Eq.trans (b := ∑ x, w x) ?_ ?_
  · exact Fintype.sum_equiv (pairIntersectionEquiv n r v) _ _ fun x =>
      weight_prod (fun a => (x.2.val a).1) (fun a => (x.2.val a).2) s t g
  · simp only [w, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]

end HookLean.Young
