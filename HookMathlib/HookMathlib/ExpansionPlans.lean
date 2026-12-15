import HookMathlib.ArrayDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Laplace expansion and the insertion algorithm

Inserting the first leg at position `i` chooses the entry in row `i` of column zero.
The tail of the insertion algorithm uses precisely the remaining rows and columns.
Comparing with Laplace expansion accounts for all signs and multiplicities, even
when distinct permutations give identical lists.
-/

namespace HookLean.Young

open Paired

variable {R : Type*} [CommRing R] (H : ℕ → ℕ → R)

private def term (xs : List ℕ) (u : ℕ × List ℕ) : R :=
  (-1 : R) ^ u.1 * ((xs.zip u.2).map fun v => H v.1 v.2).prod

private theorem term_cons (x y : ℕ) (xs : List ℕ) (u : ℕ × List ℕ) :
    term H (x :: xs) (u.1, y :: u.2) = H x y * term H xs u := by
  simp only [term, List.zip_cons_cons, List.map_cons, List.prod_cons]
  ac_rfl

/-- The insertion position gives the row of the cofactor and contributes its sign. -/
private theorem sum_place {d : ℕ} (p : Fin (d + 1) → ℕ) (y k : ℕ)
    (ys : List ℕ) (h : ys.length = d) :
    ((place y k ys).map (term H (List.ofFn p))).sum =
      ∑ i : Fin (d + 1), (-1 : R) ^ i.val * H (p i) y *
        term H (List.ofFn fun j => p (i.succAbove j)) (k, ys) := by
  induction d generalizing k ys with
  | zero =>
    have := List.length_eq_zero_iff.mp h
    subst ys
    simp [place, term, List.ofFn_succ, mul_comm]
  | succ d ih =>
    obtain _ | ⟨z, zs⟩ := ys
    · simp at h
    rw [List.length_cons, Nat.succ.injEq] at h
    rw [place, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
    rw [List.ofFn_succ (f := p)]
    congr 1
    · simpa only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero] using
        term_cons H (p 0) y (List.ofFn fun i => p i.succ) (k, z :: zs)
    · rw [List.map_map]
      simp only [Function.comp_def, term_cons]
      rw [List.sum_map_mul_left, ih _ _ _ h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.ofFn_succ (f := fun j => p (i.succ.succAbove j))]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.val_succ, term,
        List.zip_cons_cons, List.map_cons, List.prod_cons, pow_succ]
      ac_rfl

private theorem sum_orders {d : ℕ} (p : Fin (d + 1) → ℕ) (y : ℕ)
    (us : List (ℕ × List ℕ)) (h : ∀ u ∈ us, u.2.length = d) :
    ((us.flatMap fun u => place y u.1 u.2).map (term H (List.ofFn p))).sum =
      ∑ i : Fin (d + 1), (-1 : R) ^ i.val * H (p i) y *
        (us.map (term H (List.ofFn fun j => p (i.succAbove j)))).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append,
      sum_place H p y u.1 u.2 (h u (by simp)), ih (fun v hv => h v (List.mem_cons_of_mem u hv))]
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]

private theorem det_eq_orders {d : ℕ} (p q : Fin d → ℕ) :
    (Matrix.of fun i j => H (p i) (q j)).det =
      ((orders (List.ofFn q)).map (term H (List.ofFn p))).sum := by
  induction d with
  | zero => simp [orders, term]
  | succ d ih =>
    rw [Matrix.det_succ_column_zero, List.ofFn_succ (f := q), orders,
      sum_orders H p (q 0) _ (fun u hu => (ordered hu).length_eq.trans List.length_ofFn)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg ((-1 : R) ^ i.val * H (p i) (q 0) * ·)
      (ih (fun j => p (i.succAbove j)) (fun j => q j.succ))

/-- The signed plans compute any determinant whose entries are functions of
one row parameter and one column parameter. -/
theorem det_eq_plans {d : ℕ} (p q : Fin d → ℕ) :
    (Matrix.of fun i j => H (p i) (q j)).det =
      ((plans (List.ofFn fun i => (p i, q i))).map fun u =>
        (-1 : R) ^ u.1 * (u.2.map fun v => H v.1 v.2).prod).sum := by
  rw [det_eq_orders, plans, List.map_map, List.map_ofFn, List.map_ofFn]
  rfl

/-- The two entries of each pair of margins add up to its hook size. -/
theorem sum_margin (a : Axis) (k : Choice a) : ∑ i, margin a k i = size a := by
  have heq : size a = ∑ i, ((a.get i).1 + (a.get i).2 + 1) := by
    conv => lhs; unfold size; rw [← List.ofFn_get a, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [heq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool, margin, ↓reduceIte, Bool.false_eq_true]
  have := (k i).isLt
  omega

/-- Expand the product of hooks for a fixed plan. The dependent finite
product of choices includes the endpoint `k = 0` for every leg. -/
theorem prod_hooks_eq_choices (h e : ℕ → R)
    (hexp : ∀ p q, H p q = ∑ k : Fin (q + 1), (-1 : R) ^ (q - k.val) *
      (h (p + q + 1 - k.val) * e k.val)) (a : Axis) :
    (a.map fun v => H v.1 v.2).prod =
      ∑ k : Choice a, (hookSign a k : R) *
        ∏ i : Block a, if i.2 then e (margin a k i) else h (margin a k i) := by
  have heq : (a.map fun v => H v.1 v.2).prod =
      ∏ i, H (a.get i).1 (a.get i).2 := by
    conv => lhs; rw [← List.ofFn_get a, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [heq]
  simp_rw [hexp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_prod_type]
  simp only [hookSign, Int.cast_pow, Int.cast_neg, Int.cast_one, Fintype.prod_bool,
    margin, ↓reduceIte, Bool.false_eq_true]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun _ _ => mul_comm _ _)

end HookLean.Young
