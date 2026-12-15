import HookMathlib.OrbitWeight

/-!
# Signed orbit counting for three ordered block partitions

The common refinement of three colorings labels points by triples. We group
these joint colorings by their intersection sizes. For fixed sizes the
stabilizer calculation of `signed_burnside` contributes exactly `n!` if
every sign cell has size at most one, and contributes zero otherwise.
-/

noncomputable section
namespace HookLean.Young

open Equiv
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n : ℕ}

/-- The plane sums without the sign-cell capacities. -/
def HasMargins (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) (x : I × J × K → Fin (n+1)) : Prop :=
  (∀ i, ∑ j, ∑ k, (x (i,j,k)).val = r i) ∧
  (∀ j, ∑ i, ∑ k, (x (i,j,k)).val = v j) ∧
  (∀ k, ∑ i, ∑ j, (x (i,j,k)).val = w k)

/-- A joint color has odd sign exactly when the associated cell is marked. -/
def jointSign (s : I → Bool) (t : J → Bool) (u : K → Bool) (p : I × J × K) :=
  Paired.marked (s p.1, t p.2.1, u p.2.2)

variable [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- The number of points in each cell of a joint coloring. -/
def profile (f : Fin n → I) (i : I) : Fin (n+1) :=
  ⟨Fintype.card (Fiber f i), Nat.lt_succ_of_le
    ((Fintype.card_subtype_le (fun x => f x = i)).trans_eq (Fintype.card_fin _))⟩

omit [Fintype J] in
private theorem profile_comp (f : Fin n → I) (h : I → J) (j : J) :
    Fintype.card (Fiber (fun x => h (f x)) j) =
      ∑ i, if h i = j then (profile f i).val else 0 := by
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (x : Fiber f i) : f x = i := x.property
  simp only [hi, ← Finset.ite_sum_zero, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one, profile]

private theorem profile_rows (f : Fin n → I × J × K) (i : I) :
    Fintype.card (Fiber (fun x => (f x).1) i) =
      ∑ j, ∑ k, (profile f (i,j,k)).val := by
  rw [profile_comp f Prod.fst i, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp only [Fintype.sum_ite_eq', Fintype.sum_prod_type]

private theorem profile_columns (f : Fin n → I × J × K) (j : J) :
    Fintype.card (Fiber (fun x => (f x).2.1) j) =
      ∑ i, ∑ k, (profile f (i,j,k)).val := by
  rw [profile_comp f (fun p => p.2.1) j, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fintype.sum_ite_eq']

private theorem profile_layers (f : Fin n → I × J × K) (k : K) :
    Fintype.card (Fiber (fun x => (f x).2.2) k) =
      ∑ i, ∑ j, (profile f (i,j,k)).val := by
  rw [profile_comp f (fun p => p.2.2) k, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fintype.sum_ite_eq']

private def SplitSizes (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) (f : Fin n → I × J × K) : Prop :=
  (∀ i, Fintype.card (Fiber (fun x => (f x).1) i) = r i) ∧
  (∀ j, Fintype.card (Fiber (fun x => (f x).2.1) j) = v j) ∧
  (∀ k, Fintype.card (Fiber (fun x => (f x).2.2) k) = w k)

private def splitEquiv (n : ℕ) (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :
    {f : Fin n → I × J × K // SplitSizes r v w f} ≃
      Coloring n r × Coloring n v × Coloring n w where
  toFun f := (⟨fun x => (f.val x).1, f.property.1⟩, ⟨fun x => (f.val x).2.1, f.property.2.1⟩,
    ⟨fun x => (f.val x).2.2, f.property.2.2⟩)
  invFun f := ⟨fun x => (f.1.val x, f.2.1.val x, f.2.2.val x),
    f.1.property, f.2.1.property, f.2.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A triple of ordered block partitions is the same as its intersection
array together with an ordered partition into the cells of that array. -/
def intersectionEquiv (n : ℕ) (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :
    (Σ x : {x : I × J × K → Fin (n+1) // HasMargins r v w x},
      Coloring n (fun p => (x.val p).val)) ≃
      Coloring n r × Coloring n v × Coloring n w := by
  refine Equiv.trans ?_ (splitEquiv n r v w)
  refine Equiv.trans ?_ (sigmaSubtypeFiberEquivSubtype profile
    (p := SplitSizes r v w) (q := HasMargins r v w) ?_)
  · refine sigmaCongrRight fun x => subtypeEquivRight fun f => ?_
    rw [funext_iff]
    simp only [Fin.ext_iff, profile]
  · intro f
    simp only [SplitSizes, HasMargins, profile_rows, profile_columns, profile_layers]

private theorem weight_joint (f : Fin n → I × J × K)
    (s : I → Bool) (t : J → Bool) (u : K → Bool) (g : Perm (Fin n)) :
    weight f (jointSign s t u) g = weight (fun x => (f x).1) s g *
      weight (fun x => (f x).2.1) t g * weight (fun x => (f x).2.2) u g := by
  rw [mul_assoc, ← weight_prod, ← weight_prod]
  exact congrArg (fun v => weight f v g)
    (funext fun p => Bool.xor_assoc (s p.1) (t p.2.1) (u p.2.2))

open scoped Classical in
/-- Group the fixed triples by their intersection array, retaining all
cell signs. No capacity restrictions have yet been imposed. -/
theorem youngChar_refine (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) (g : Perm (Fin n)) :
    youngChar s r g * youngChar t v g * youngChar u w g =
      ∑ x : {x : I × J × K → Fin (n+1) // HasMargins r v w x},
        youngChar (jointSign s t u) (fun p => (x.val p).val) g := by
  unfold youngChar
  let W (f : Coloring n r × Coloring n v × Coloring n w) :=
    weight f.1.val s g * weight f.2.1.val t g * weight f.2.2.val u g
  refine Eq.trans (b := ∑ f, W f) ?_ ?_
  · simp only [Fintype.sum_prod_type, W, ← Finset.mul_sum, ← Finset.sum_mul]
  · symm
    rw [← Fintype.sum_sigma']
    refine Fintype.sum_equiv (intersectionEquiv n r v w) _ _ fun x => ?_
    exact weight_joint x.2.val s t u g

omit [DecidableEq I] [DecidableEq J] [DecidableEq K] in
private theorem total_of_margins (r : I → ℕ) (v : J → ℕ) (w : K → ℕ)
    (hr : ∑ i, r i = n) (x : I × J × K → Fin (n+1)) (hx : HasMargins r v w x) :
    ∑ p, (x p).val = n := by
  simp only [Fintype.sum_prod_type, hx.1, hr]

/-- Signed orbit counting for the triple intersections of Proposition 3.1.
Only the first total needs to be prescribed. Inconsistent margins make
both sides vanish. -/
theorem signed_orbit_count (n : ℕ) (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) (hr : ∑ i, r i = n) :
    (∑ g : Perm (Fin n), youngChar s r g * youngChar t v g * youngChar u w g) =
      (n.factorial : ℤ) * (count n s t u r v w : ℤ) := by
  classical
  let A := {x : I × J × K → Fin (n+1) // HasMargins r v w x}
  let cap (x : I × J × K → Fin (n+1)) := ∀ p, jointSign s t u p = true → (x p).val ≤ 1
  have hcard : Fintype.card {x : A // cap x.val} = count n s t u r v w := by
    unfold count
    refine @Fintype.card_congr _ _ ?_ ?_ ?_
    refine (subtypeSubtypeEquivSubtypeInter (HasMargins r v w) cap).trans ?_
    exact subtypeEquivRight fun x => by
      simp only [HasMargins, cap, jointSign, Admissible, and_assoc]
  simp_rw [youngChar_refine]
  rw [Finset.sum_comm]
  refine Eq.trans (b := ∑ x : A, if cap x.val then (n.factorial : ℤ) else 0) ?_ ?_
  · apply Finset.sum_congr rfl
    intro x _
    exact signed_burnside n (jointSign s t u) (fun p => (x.val p).val)
      (total_of_margins r v w hr x.val x.property)
  · rw [← Finset.sum_filter, Finset.sum_const, ← hcard, Fintype.card_subtype,
      nsmul_eq_mul, mul_comm]

end HookLean.Young
