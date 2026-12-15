import HookMathlib.Arrays
import HookMathlib.YoungDoubleCosets

/-!
# The diagonal action on triples of ordered block partitions

Passing to the common refinement records an array. Its fibres are the
orbits of the simultaneous permutation action. The stabilizer of a
representative is the direct product of symmetric groups on the cells.
This gives the orbit interpretation of the signed count, including
empty cells and blocks.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {n : ℕ} {r : I → ℕ} {v : J → ℕ} {w : K → ℕ}

abbrev Triples (n : ℕ) (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :=
  Coloring n r × Coloring n v × Coloring n w

abbrev AllArrays (n : ℕ) (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :=
  {x : I × J × K → Fin (n+1) // HasMargins r v w x}

def joint (x : Triples n r v w) (i : Fin n) := (x.1.val i,x.2.1.val i,x.2.2.val i)

omit [Fintype I] [Fintype J] [Fintype K] in
theorem joint_injective : Function.Injective (joint (n := n) (r := r) (v := v) (w := w)) := by
  intro x y h
  exact Prod.ext (Subtype.ext (funext fun i => congrArg Prod.fst (congrFun h i)))
    (Prod.ext (Subtype.ext (funext fun i => congrArg (fun t => t.2.1) (congrFun h i)))
      (Subtype.ext (funext fun i => congrArg (fun t => t.2.2) (congrFun h i))))

/-- The symmetric group permutes the underlying points in all three
ordered partitions simultaneously. -/
@[instance_reducible] def diagonalAction : MulAction (Perm (Fin n)) (Triples n r v w) where
  smul a x := (translate x.1 a,translate x.2.1 a,translate x.2.2 a)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] diagonalAction

omit [Fintype I] [Fintype J] [Fintype K] in
theorem translate_triple (x y : Triples n r v w) (a : Perm (Fin n)) :
    a • y = x ↔ ∀ i, joint x (a i) = joint y i := by
  constructor
  · rintro rfl i
    change joint y (a.symm (a i)) = _
    rw [Equiv.symm_apply_apply]
  · intro h
    apply joint_injective
    funext i
    change joint y (a.symm i) = joint x i
    simpa only [Equiv.apply_symm_apply] using (h (a.symm i)).symm

def intersectionArray (x : Triples n r v w) : AllArrays n r v w :=
  ((intersectionEquiv n r v w).symm x).1

theorem intersectionArray_val (x : Triples n r v w) :
    (intersectionArray x).val = profile (joint x) := rfl

theorem array_orbit_iff (x y : Triples n r v w) :
    intersectionArray x = intersectionArray y ↔ x ∈ MulAction.orbit (Perm (Fin n)) y := by
  simp only [Subtype.ext_iff, intersectionArray_val, profile_eq_iff, MulAction.mem_orbit_iff,
    translate_triple]

theorem intersectionArray_surjective (h : ∑ i, r i = n) :
    Function.Surjective (intersectionArray (n := n) (r := r) (v := v) (w := w)) := by
  intro M
  let c := coloringOfSum _ (total_of_margins r v w h M.val M.property)
  exact ⟨intersectionEquiv n r v w ⟨M,c⟩,
    congrArg Sigma.fst ((intersectionEquiv n r v w).symm_apply_apply _)⟩

abbrev TripleOrbits (n : ℕ) (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :=
  MulAction.orbitRel.Quotient (Perm (Fin n)) (Triples n r v w)

/-- Every prescribed-margin array occurs, with exactly one orbit per array. -/
def arrayOrbits (v : J → ℕ) (w : K → ℕ) (h : ∑ i, r i = n) :
    TripleOrbits n r v w ≃ AllArrays n r v w := by
  refine Equiv.ofBijective (Quotient.lift intersectionArray
    (fun x y hxy => (array_orbit_iff x y).mpr hxy)) ⟨?_,?_⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun a b he =>
      Quotient.sound ((array_orbit_iff a b).mp he)
  · intro M
    obtain ⟨x,hx⟩ := intersectionArray_surjective h M
    exact ⟨Quotient.mk _ x,hx⟩

omit [Fintype I] [Fintype J] [Fintype K] in
theorem triple_stabilizer (x : Triples n r v w) :
    MulAction.stabilizer (Perm (Fin n)) x = youngSubgroup (joint x) := by
  ext a
  rw [MulAction.mem_stabilizer_iff, mem_youngSubgroup, translate_triple]

def tripleStabilizerIso (x : Triples n r v w) :
    ↥(MulAction.stabilizer (Perm (Fin n)) x) ≃*
      ((p : I × J × K) → Perm (Fin ((intersectionArray x).val p).val)) := by
  rw [triple_stabilizer]
  exact youngIso (r := fun p => ((intersectionArray x).val p).val) ⟨joint x,fun _ => rfl⟩

/-- Inside one orbit the common refinement is an arbitrary ordered
partition of the points into the cells of its array. -/
def orbitCells (x : Triples n r v w) :
    ↥(MulAction.orbit (Perm (Fin n)) x) ≃
      Coloring n (fun p => ((intersectionArray x).val p).val) where
  toFun y := ⟨joint y.val, fun p =>
    congrArg (fun t => t.val) (congrFun (congrArg Subtype.val
      ((array_orbit_iff y.val x).mpr y.property)) p)⟩
  invFun c := ⟨intersectionEquiv n r v w ⟨intersectionArray x,c⟩,
    (array_orbit_iff _ x).mp (by unfold intersectionArray at *; rw [Equiv.symm_apply_apply])⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem array_orbit_size (x : Triples n r v w) :
    Nat.card (MulAction.orbit (Perm (Fin n)) x) *
      (∏ p, ((intersectionArray x).val p).val.factorial) = n.factorial := by
  rw [Nat.card_congr (orbitCells x), Nat.card_eq_fintype_card]
  exact card_coloring_mul n _ (total_of_margins r v w (coloring_total x.1) _
    (intersectionArray x).property)

open scoped Classical in
/-- The exact term of the signed Burnside sum contributed by one
orbit. The product of the three weights vanishes off the stabilizer.
A transposition in an oversized sign cell cancels its stabilizer sum. -/
theorem signed_orbit_term (s : I → Bool) (t : J → Bool) (u : K → Bool) (x : Triples n r v w) :
    (∑ g : Perm (Fin n), ∑ y : ↥(MulAction.orbit (Perm (Fin n)) x),
      weight y.val.1.val s g * weight y.val.2.1.val t g * weight y.val.2.2.val u g) =
      if Admissible s t u r v w (intersectionArray x).val then (n.factorial : ℤ) else 0 := by
  have hm := (intersectionArray x).property
  have hc : Admissible s t u r v w (intersectionArray x).val ↔
      ∀ p, jointSign s t u p = true → ((intersectionArray x).val p).val ≤ 1 :=
    ⟨fun h => h.2.2.2, fun h => ⟨hm.1,hm.2.1,hm.2.2,h⟩⟩
  simp only [hc]
  rw [← signed_burnside n (jointSign s t u) _
    (total_of_margins r v w (coloring_total x.1) _ hm)]
  apply Finset.sum_congr rfl
  intro g _
  exact Fintype.sum_equiv (orbitCells x) _ _ fun y => (weight_joint (joint y.val) s t u g).symm

theorem arrayOrbits_apply (h : ∑ i, r i = n) (x : Triples n r v w) :
    arrayOrbits v w h (Quotient.mk _ x) = intersectionArray x := rfl

/-- Every representative has at most one point in each sign cell. -/
def AllowedOrbit (s : I → Bool) (t : J → Bool) (u : K → Bool) (q : TripleOrbits n r v w) :=
  ∀ x : Triples n r v w, Quotient.mk _ x = q →
    ∀ p, jointSign s t u p = true → Fintype.card (Fiber (joint x) p) ≤ 1

theorem allowed_iff (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (h : ∑ i, r i = n) (q : TripleOrbits n r v w) :
    AllowedOrbit s t u q ↔ Admissible s t u r v w (arrayOrbits v w h q).val := by
  constructor
  · refine Quotient.inductionOn q fun x hx => ?_
    have hm := (intersectionArray x).property
    exact ⟨hm.1,hm.2.1,hm.2.2,hx x rfl⟩
  · rintro he x rfl
    exact he.2.2.2

/-- The actual quotient, restricted to admissible orbits, is counted
by N. Hence the cap test may be performed on any representative. -/
def allowedOrbitEquiv (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (v : J → ℕ) (w : K → ℕ) (h : ∑ i, r i = n) :
    {q : TripleOrbits n r v w // AllowedOrbit s t u q} ≃
      {x : I × J × K → Fin (n+1) // Admissible s t u r v w x} := by
  let e := (arrayOrbits v w h).subtypeEquiv (p := AllowedOrbit s t u)
    (q := fun x : AllArrays n r v w => Admissible s t u r v w x.val) (allowed_iff s t u h)
  refine e.trans ?_
  exact {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1,x.property.2.1,x.property.2.2.1⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

theorem allowed_orbit_count (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (v : J → ℕ) (w : K → ℕ) (h : ∑ i, r i = n) :
    Nat.card {q : TripleOrbits n r v w // AllowedOrbit s t u q} = count n s t u r v w := by
  classical
  rw [Nat.card_congr (allowedOrbitEquiv s t u v w h)]
  exact (Arrays.count_eq_card n s t u r v w).symm

end HookLean.Young
