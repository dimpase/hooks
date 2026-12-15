import HookMathlib.YoungMatrix
import Mathlib.GroupTheory.DoubleCoset

/-!
# Young double cosets and intersection matrices

With the first block partition fixed, translate the second by a
permutation. Its matrix is unchanged precisely up to left multiplication
by the first Young subgroup and right multiplication by the second one.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {n : ℕ} {r : I → ℕ} {v : J → ℕ}

omit [Fintype I] in
theorem exists_transport (f g : Coloring n r) :
    ∃ a : Perm (Fin n), ∀ i, f.val (a i) = g.val i := by
  refine ⟨(labelBlocks g).trans (labelBlocks f).symm, fun i => ?_⟩
  change f.val ((labelBlocks f).symm (labelBlocks g i)) = _
  rw [← labelBlocks_fst f, apply_symm_apply, labelBlocks_fst]

omit [Fintype I] in
theorem profile_eq_iff (f g : Fin n → I) :
    profile f = profile g ↔ ∃ a : Perm (Fin n), ∀ i, f (a i) = g i := by
  constructor
  · intro h
    let x : Coloring n (fun i => (profile f i).val) := ⟨f,fun _ => rfl⟩
    let y : Coloring n (fun i => (profile f i).val) := ⟨g,fun i => by rw [h]; rfl⟩
    exact exists_transport x y
  · rintro ⟨a,ha⟩
    funext i
    let e : Fiber g i ≃ Fiber f i := a.subtypeEquiv (fun j => by rw [ha])
    exact Fin.ext (Fintype.card_congr e.symm)

theorem matrix_orbit_iff (f f' : Coloring n r) (g g' : Coloring n v) :
    intersectionMatrix f g = intersectionMatrix f' g' ↔
      ∃ a : Perm (Fin n), (∀ i, f.val (a i) = f'.val i) ∧ (∀ i, g.val (a i) = g'.val i) := by
  rw [Subtype.ext_iff, intersectionMatrix, intersectionMatrix]
  simp only [profile_eq_iff, Prod.mk.injEq, forall_and]

omit [Fintype I] [Fintype J] in
/-- The point stabilizer for the diagonal action on pairs. -/
theorem intersection_stabilizer (f : Coloring n r) (g : Coloring n v) :
    youngSubgroup f.val ⊓ youngSubgroup g.val =
      youngSubgroup (fun i => (f.val i,g.val i)) := by
  ext a
  simp only [Subgroup.mem_inf, mem_youngSubgroup, Prod.mk.injEq, forall_and]

/-- Arbitrary independent permutations within all the cells. -/
def intersectionIso (f : Coloring n r) (g : Coloring n v) :
    ↥(youngSubgroup f.val ⊓ youngSubgroup g.val) ≃*
      ((p : I × J) → Perm (Fin ((intersectionMatrix f g).val p).val)) := by
  rw [intersection_stabilizer]
  exact youngIso (r := fun p => ((intersectionMatrix f g).val p).val)
    ⟨fun i => (f.val i,g.val i), fun _ => rfl⟩

omit [Fintype I] in
def translate (f : Coloring n r) (a : Perm (Fin n)) : Coloring n r :=
  ⟨fun i => f.val (a⁻¹ i), fun i => (Fintype.card_congr
    (subtypeEquivOfSubtype (p := fun j => f.val j = i) a⁻¹)).trans (f.property i)⟩

variable (f : Coloring n r) (g : Coloring n v)

def relativeMatrix (a : Perm (Fin n)) := intersectionMatrix f (translate g a)

theorem relativeMatrix_eq_iff (a b : Perm (Fin n)) :
    relativeMatrix f g a = relativeMatrix f g b ↔
      DoubleCoset.mk (youngSubgroup f.val) (youngSubgroup g.val) a =
        DoubleCoset.mk (youngSubgroup f.val) (youngSubgroup g.val) b := by
  rw [DoubleCoset.eq, relativeMatrix, relativeMatrix, matrix_orbit_iff]
  simp only [translate, mem_youngSubgroup]
  constructor
  · rintro ⟨x,hx,hy⟩
    refine ⟨x⁻¹, fun i => ?_, a⁻¹*x*b, fun i => ?_, by group⟩
    · simpa using (hx (x⁻¹ i)).symm
    · simpa using hy (b i)
  · rintro ⟨x,hx,y,hy,rfl⟩
    refine ⟨x⁻¹, fun i => ?_, fun i => ?_⟩
    · simpa using (hx (x⁻¹ i)).symm
    · simpa using hy (y⁻¹ (a⁻¹ (x⁻¹ i)))

theorem relativeMatrix_surjective : Function.Surjective (relativeMatrix f g) := by
  intro M
  let c := coloringOfSum _ (matrix_total M (coloring_total f))
  let y := pairIntersectionEquiv n r v ⟨M,c⟩
  obtain ⟨a,ha⟩ := exists_transport f y.1
  obtain ⟨b,hb⟩ := exists_transport g y.2
  refine ⟨a*b⁻¹, Eq.trans ?_ (pairIntersection_matrix M c)⟩
  apply (matrix_orbit_iff f y.1 _ y.2).mpr
  exact ⟨a,ha,fun i => by simpa [translate] using hb i⟩

/-- The double-coset parametrization in Section 2.3. -/
def youngDoubleCosets :
    DoubleCoset.Quotient (G := Perm (Fin n)) ↑(youngSubgroup f.val) ↑(youngSubgroup g.val) ≃
      Intersections n r v := by
  refine Equiv.ofBijective (fun q => relativeMatrix f g q.out) ⟨?_,?_⟩
  · intro q t h
    exact (DoubleCoset.out_eq' q).symm.trans
      (((relativeMatrix_eq_iff f g _ _).mp h).trans (DoubleCoset.out_eq' t))
  · intro M
    obtain ⟨a,rfl⟩ := relativeMatrix_surjective f g M
    exact ⟨DoubleCoset.mk _ _ a, (relativeMatrix_eq_iff f g _ _).mpr (DoubleCoset.out_eq' _)⟩

theorem youngDoubleCosets_mk (a : Perm (Fin n)) :
    youngDoubleCosets f g (DoubleCoset.mk _ _ a) = intersectionMatrix f (translate g a) :=
  (relativeMatrix_eq_iff f g _ _).mpr (DoubleCoset.out_eq' _)

end HookLean.Young
