import HookMathlib.RestrictionDefs
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# The generating function for the flows

The coefficient ring is the Laurent polynomial ring on the `2r` row and
column indices, realized as the group algebra of integer exponent vectors.
The power series variable `X` is the variable `t` in Section 7.
-/

noncomputable section
namespace HookLean.Young.FlowSeries
open PowerSeries Finset

abbrev Edge (r : ℕ) := Side r × Side r
abbrev Laurent (r : ℕ) := AddMonoidAlgebra ℤ (Side r → ℤ)
abbrev Series (r : ℕ) := PowerSeries (Laurent r)

variable {r : ℕ}

/-- Outflow minus inflow of a unit directed edge. -/
def direction (e : Edge r) (i : Side r) : ℤ :=
  (if e.1 = i then 1 else 0) - (if e.2 = i then 1 else 0)

/-- The Laurent monomial `xᵢ/xₖ`. -/
def ratio (e : Edge r) : Laurent r := AddMonoidAlgebra.single (direction e) 1

/-- Weight of one unit on an edge. -/
def arrow (e : Edge r) : Series r := C (ratio e) * X

/-- The geometric factor in the denominator, with constant coefficient one. -/
def geometric (e : Edge r) : Series r := invOfUnit (1 - arrow e) 1

theorem geometric_mul (e : Edge r) : geometric e * (1 - arrow e) = 1 :=
  invOfUnit_mul _ _ (by simp [arrow])

theorem coeff_geometric (e : Edge r) (n : ℕ) : coeff n (geometric e) = ratio e ^ n := by
  induction n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply, geometric]
  | succ n ih =>
    have h := congrArg (coeff (n+1)) (geometric_mul e)
    rw [mul_sub, mul_one, arrow, ← mul_assoc, map_sub, coeff_succ_mul_X, coeff_mul_C, ih,
      coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_eq_zero, ← pow_succ] at h
    exact h

theorem arrow_diag (p : Side r) : arrow (p,p) = X := by
  have h : direction (p,p) = 0 := by ext i; simp [direction]
  simp [arrow, ratio, h, ← AddMonoidAlgebra.one_def]

/-- The two ordered-pair products with their diagonal factors collected.
The `2r-1` exponent omits the first row diagonal. -/
def phi (r : ℕ) : Series r :=
  (1 + X)^(2*r - 1) *
    (∏ e : Edge r with e.1.1 = e.2.1 ∧ e.1 ≠ e.2, (1 + arrow e)) *
    (∏ e : Edge r with e.1.1 ≠ e.2.1, geometric e)

/-- Extract the coefficient of `t^j x^δ`. -/
def extract (j : ℕ) (δ : Side r → ℤ) (f : Series r) : ℤ :=
  (coeff j f).coeff δ

/-- Give every ordered pair its own factor, using one for the deleted loop. -/
def factor (e : Edge r) : Series r :=
  if e.1 = e.2 ∧ e.1.1 = false ∧ e.1.2.val = 0 then 1
  else if e.1.1 = e.2.1 then 1 + arrow e else geometric e

private theorem diagonal_edges (r : ℕ) :
    (univ.filter (fun e : Edge r => e.1.1 = e.2.1 ∧ e.1 = e.2)) =
      univ.image (fun p : Side r => (p,p)) := by
  ext ⟨p,q⟩
  simp only [mem_filter, mem_univ, true_and, mem_image, Prod.mk.injEq, exists_eq_left]
  exact ⟨And.right,fun h => ⟨congrArg Prod.fst h,h⟩⟩

private theorem count_diag (r : ℕ) :
    #(univ.filter fun p : Side r => ¬ (p.1 = false ∧ p.2.val = 0)) = 2*r-1 := by
  cases r with
  | zero => simp [Side]
  | succ r =>
    have h (p : Side (r+1)) : ¬ (p.1 = false ∧ p.2.val = 0) ↔ p ≠ (false,0) := by
      rw [Ne, Prod.ext_iff]
      exact not_congr (and_congr_right' ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩)
    simp_rw [h]
    rw [filter_ne', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]

private theorem diagonal_prod (r : ℕ) :
    (∏ e : Edge r with e.1.1 = e.2.1 ∧ e.1 = e.2, factor e) = (1+X)^(2*r-1) := by
  rw [diagonal_edges, prod_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  simp only [factor, true_and, ↓reduceIte, arrow_diag]
  rw [prod_ite, prod_const_one, one_mul, prod_const, count_diag]

theorem phi_eq_prod (r : ℕ) : phi r = ∏ e : Edge r, factor e := by
  rw [← prod_filter_mul_prod_filter_not univ (fun e : Edge r => e.1.1 = e.2.1) factor,
    ← prod_filter_mul_prod_filter_not _ (fun e : Edge r => e.1 = e.2) factor,
    filter_filter, filter_filter, diagonal_prod, phi]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine congrArg (fun z => (1+X)^(2*r-1) * z) ?_
    refine prod_congr rfl fun e he => ?_
    obtain ⟨hs,ho⟩ := (mem_filter.mp he).2
    simp only [factor, hs, ho, false_and, ↓reduceIte]
  · refine prod_congr rfl fun e he => ?_
    have hs : e.1.1 ≠ e.2.1 := (mem_filter.mp he).2
    have ho : e.1 ≠ e.2 := fun h => hs (congrArg Prod.fst h)
    simp only [factor, hs, ho, false_and, ↓reduceIte]

end HookLean.Young.FlowSeries
