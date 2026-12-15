import HookMathlib.MatrixDefs

/-!
# Splitting the entries of a matrix into two layers

For a matrix entry `m` the two layer sizes sum to `m`. The marking caps
the lower layer by one if the row and column have opposite parity,
and the upper layer by one otherwise. Thus the upper layer is
`shift p m` plus a bit, with no choice at empty cells.
-/

noncomputable section
namespace HookLean.Hooks

open Polynomial
variable {d e n : ℕ}

abbrev BoundedTable (d e n : ℕ) := Cell d e → Fin (n+1)

def entries (M : BoundedTable d e n) : Table d e := fun p => (M p).val

/-- Matrices of total size `n` and prescribed margins. -/
def matrices (n : ℕ) (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) :
    Finset (BoundedTable d e n) :=
  Finset.univ.filter fun M => total (entries M) = n ∧ rows (entries M) = r ∧ cols (entries M) = v

@[simp]
theorem mem_matrices {r : Fin (2*d) → ℕ} {v : Fin (2*e) → ℕ} {M : BoundedTable d e n} :
    M ∈ matrices n r v ↔ total (entries M) = n ∧ rows (entries M) = r ∧ cols (entries M) = v := by
  simp [matrices]

namespace Split

private theorem marked_iff (p : Cell d e) (b : Bool) :
    Paired.marked (mark p.1, mark p.2, b) = true ↔
      if b then ¬opposite p else opposite p := by
  rcases Nat.mod_two_eq_zero_or_one p.1.val with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one p.2.val with h' | h' <;>
    cases b <;> simp [opposite, Paired.marked, mark, h, h']

/-- Each occupied cell contributes two choices. -/
abbrev Digit (m : ℕ) := Fin (occupied m + 1)

def upper (p : Cell d e) (m : ℕ) (a : Digit m) := shift p m + a.val

theorem factor_sum (p : Cell d e) (m : ℕ) :
    factor p m = ∑ a : Digit m, (X : ℤ[X]) ^ upper p m a := by
  rw [factor_eq]
  cases m with
  | zero =>
    change _ = ∑ a : Fin 1, (X : ℤ[X]) ^ (shift p 0 + a.val)
    simp [occupied]
  | succ m =>
    change _ = ∑ a : Fin 2, (X : ℤ[X]) ^ (shift p (m+1) + a.val)
    simp [occupied, Fin.sum_univ_succ, pow_succ, mul_add]

private theorem upper_le (p : Cell d e) (m : ℕ) (a : Digit m) :
    upper p m a ≤ m := by
  have ha := a.isLt
  unfold upper shift
  unfold occupied at ha
  split <;> split at ha <;> omega

private theorem caps (p : Cell d e) (m : ℕ) (a : Digit m) :
    (opposite p → m - upper p m a ≤ 1) ∧ (¬opposite p → upper p m a ≤ 1) := by
  have ha := a.isLt
  have hocc : occupied m ≤ 1 := by unfold occupied; split <;> omega
  by_cases hp : opposite p <;> simp [upper, shift, hp] <;> omega

private theorem exists_digit (p : Cell d e) (m a b : ℕ) (hm : a + b = m)
    (ha : opposite p → a ≤ 1) (hb : ¬opposite p → b ≤ 1) :
    ∃ c : Digit m, upper p m c = b := by
  by_cases hp : opposite p
  · specialize ha hp
    refine ⟨⟨b - shift p m, ?_⟩, ?_⟩
    · simp only [occupied, shift, ite_eq_left hp]
      split <;> omega
    · simp only [upper, shift, ite_eq_left hp]
      omega
  · specialize hb hp
    refine ⟨⟨b, ?_⟩, by simp [upper, shift, hp]⟩
    unfold occupied
    split <;> omega

abbrev Digits (M : BoundedTable d e n) := (p : Cell d e) → Digit (entries M p)

/-- The degree records the sum of the upper layer. -/
def degree (M : BoundedTable d e n) (a : Digits M) : ℕ :=
  ∑ p, upper p (entries M p) (a p)

theorem product (M : BoundedTable d e n) :
    (∏ p, factor p (entries M p)) = ∑ a : Digits M, (X : ℤ[X]) ^ degree M a := by
  simp_rw [factor_sum, Fintype.prod_sum, Finset.prod_pow_eq_pow_sum, degree]

abbrev Layers (d e n : ℕ) := Fin (2*d) × Fin (2*e) × Bool → Fin (n+1)

/-- Fill the two layers using the chosen bits. -/
def fill (M : BoundedTable d e n) (a : Digits M) : Layers d e n := fun q =>
  let p := (q.1, q.2.1)
  let b := upper p (entries M p) (a p)
  if q.2.2 then ⟨b, lt_of_le_of_lt (upper_le p _ _) (M p).isLt⟩
  else ⟨entries M p - b, lt_of_le_of_lt (Nat.sub_le _ _) (M p).isLt⟩

/-- Add the two layers, before imposing bounds on this sum. -/
def collapse (x : Layers d e n) : Table d e :=
  fun p => (x (p.1,p.2,false)).val + (x (p.1,p.2,true)).val

theorem collapse_fill (M : BoundedTable d e n) (a : Digits M) :
    collapse (fill M a) = entries M := by
  funext p
  exact Nat.sub_add_cancel (upper_le p (entries M p) (a p))

private theorem degree_le (M : BoundedTable d e n) (a : Digits M) :
    degree M a ≤ total (entries M) :=
  Finset.sum_le_sum fun p _ => upper_le p _ (a p)

private theorem degree_eq (M : BoundedTable d e n) (a : Digits M) :
    degree M a = ∑ i, ∑ j, (fill M a (i,j,true)).val := by
  rw [degree, Fintype.sum_prod_type]
  rfl

private theorem total_collapse (x : Layers d e n) :
    total (collapse x) = (∑ i, ∑ j, (x (i,j,false)).val) +
      ∑ i, ∑ j, (x (i,j,true)).val := by
  simp only [total, collapse, Fintype.sum_prod_type, Finset.sum_add_distrib]

private theorem rows_collapse (x : Layers d e n) (i : Fin (2*d)) :
    rows (collapse x) i = ∑ j, ∑ b, (x (i,j,b)).val := by
  simp only [rows, collapse, Fintype.sum_bool, add_comm]

private theorem cols_collapse (x : Layers d e n) (j : Fin (2*e)) :
    cols (collapse x) j = ∑ i, ∑ b, (x (i,j,b)).val := by
  simp only [cols, collapse, Fintype.sum_bool, add_comm]

variable {r : Fin (2*d) → ℕ} {v : Fin (2*e) → ℕ}

private theorem fill_admissible (M : BoundedTable d e n) (hM : M ∈ matrices n r v)
    (a : Digits M) :
    Young.Admissible mark mark id r v (sliceSizes n (degree M a)) (fill M a) := by
  obtain ⟨ht, hr, hv⟩ := mem_matrices.mp hM
  refine ⟨fun i => ?_, fun j => ?_, fun b => ?_, ?_⟩
  · rw [← rows_collapse, collapse_fill, hr]
  · rw [← cols_collapse, collapse_fill, hv]
  · cases b
    · have h := total_collapse (fill M a)
      rw [collapse_fill, ht, ← degree_eq] at h
      change _ = n - degree M a
      omega
    · exact (degree_eq M a).symm
  · rintro ⟨i, j, b⟩ hb
    have hc := caps (i,j) (entries M (i,j)) (a (i,j))
    have hp := (marked_iff (i,j) b).mp hb
    cases b
    · exact hc.1 hp
    · exact hc.2 hp

/-- A split matrix with prescribed margins. -/
abbrev SplitMatrix (n : ℕ) (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) :=
  Σ M : matrices n r v, Digits M.val

/-- All admissible two-layer arrays, recording the upper layer sum. -/
abbrev Slices (n : ℕ) (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) :=
  Σ k : Fin (n+1), {x : Layers d e n // Young.Admissible mark mark id r v (sliceSizes n k.val) x}

def toSlices (z : SplitMatrix n r v) : Slices n r v :=
  ⟨⟨degree z.1.val z.2, Nat.lt_succ_of_le ((degree_le z.1.val z.2).trans_eq
    (mem_matrices.mp z.1.property).1)⟩, fill z.1.val z.2, fill_admissible _ z.1.property z.2⟩

private theorem toSlices_injective : Function.Injective (@toSlices d e n r v) := by
  rintro ⟨M,a⟩ ⟨N,b⟩ he
  have hf : fill M.val a = fill N.val b := congrArg (fun y => y.2.val) he
  have hm : M = N := by
    have hc := congrArg collapse hf
    rw [collapse_fill, collapse_fill] at hc
    exact Subtype.ext (funext fun p => Fin.ext (congrFun hc p))
  subst N
  have hab : a = b := by
    funext p
    apply Fin.ext
    have ht := congrArg Fin.val (congrFun hf (p.1,p.2,true))
    exact Nat.add_left_cancel (n := shift p (entries M.val p)) ht
  rw [hab]

private theorem slices_ext (x y : Slices n r v) (hxy : x.2.val = y.2.val) : x = y := by
  obtain ⟨k,x,hx⟩ := x
  obtain ⟨l,y,hy⟩ := y
  change x = y at hxy
  subst y
  have hk : k = l := Fin.ext ((hx.2.2.1 true).symm.trans (hy.2.2.1 true))
  subst l
  rfl

private theorem toSlices_surjective : Function.Surjective (@toSlices d e n r v) := by
  rintro ⟨k,x,hx⟩
  have ht : total (collapse x) = n := by
    rw [total_collapse, hx.2.2.1 false, hx.2.2.1 true]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt)
  let M : BoundedTable d e n := fun p => ⟨collapse x p, Nat.lt_succ_of_le
    ((Finset.single_le_sum (f := collapse x) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)).trans_eq ht)⟩
  have hM : M ∈ matrices n r v := by
    refine mem_matrices.mpr ⟨ht, funext fun i => ?_, funext fun j => ?_⟩
    · exact (rows_collapse x i).trans (hx.1 i)
    · exact (cols_collapse x j).trans (hx.2.1 j)
  have hd (p : Cell d e) : ∃ a : Digit (entries M p),
      upper p (entries M p) a = (x (p.1,p.2,true)).val := by
    refine exists_digit p _ (x (p.1,p.2,false)).val _ rfl ?_ ?_
    · intro hp
      exact hx.2.2.2 (p.1,p.2,false) ((marked_iff p false).mpr hp)
    · intro hp
      exact hx.2.2.2 (p.1,p.2,true) ((marked_iff p true).mpr hp)
  let a : Digits M := fun p => (hd p).choose
  refine ⟨⟨⟨M, hM⟩, a⟩, slices_ext _ _ ?_⟩
  change fill M a = x
  funext ⟨i,j,b⟩
  apply Fin.ext
  have hu : upper (i,j) (entries M (i,j)) (a (i,j)) = (x (i,j,true)).val :=
    (hd (i,j)).choose_spec
  cases b
  · change (x (i,j,false)).val + (x (i,j,true)).val -
      upper (i,j) (entries M (i,j)) (a (i,j)) = (x (i,j,false)).val
    rw [hu, Nat.add_sub_cancel]
  · exact hu

/-- Splitting the entries is equivalent to choosing the two layers.
The sum of the upper layer recovers the third margin. -/
def splitEquiv (n : ℕ) (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) :
    SplitMatrix n r v ≃ Slices n r v :=
  Equiv.ofBijective toSlices ⟨toSlices_injective, toSlices_surjective⟩

end Split

/-- For each pair of prescribed margins, the sizes of the sign block
on the third axis are encoded by the product of the local factors. -/
theorem matrices_polynomial (n : ℕ) (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) :
    series (n+1) (fun k => (Young.count n mark mark id r v (sliceSizes n k) : ℤ)) =
      ∑ M ∈ matrices n r v, ∏ p, factor p (entries M p) := by
  classical
  calc
    _ = ∑ x : Split.Slices n r v, (X : ℤ[X]) ^ x.1.val := by
      rw [series, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_eq_natCast]
      refine congrArg (fun z : ℕ => (z : ℤ[X]) * X ^ k.val) ?_
      unfold Young.count
      refine @Fintype.card_congr _ _ ?_ ?_ (Equiv.refl _)
    _ = ∑ z : Split.SplitMatrix n r v, (X : ℤ[X]) ^ Split.degree z.1.val z.2 := by
      symm
      exact Fintype.sum_equiv (Split.splitEquiv n r v) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma, ← Finset.sum_attach (matrices n r v)]
      simp_rw [Split.product]
      rfl

end HookLean.Hooks
