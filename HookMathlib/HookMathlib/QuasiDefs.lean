import HookLean.Carry
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Eventual quasipolynomials and affine fibers

Only the unbounded tail matters for eventual quasipolynomiality. Integer
counts are evaluated against rational polynomials, one for each residue.
-/

noncomputable section
namespace HookLean.Growth
open Polynomial
open scoped Classical

def EventuallyQP (f : ℕ → ℤ) : Prop :=
  ∃ T p : ℕ, 0 < p ∧ ∃ P : ℕ → ℚ[X], ∀ t ≥ T, (f t : ℚ) = (P (t % p)).eval (t : ℚ)

variable {I : Type} {m : ℕ}

/-- Weighted sum, used only for finite sets of solutions. -/
def wcount (s : Set (I → ℕ)) (w : (I → ℕ) → ℤ) : ℤ :=
  if h : s.Finite then ∑ x ∈ h.toFinset, w x else 0

variable [Fintype I]

/-- The uncapped columns have arbitrary nonnegative integer values.
Marked columns are binary. -/
def fiber (A : I → Carry.Column m) (u v : Carry.Vec m) (t : ℕ) : Set (I → ℕ) :=
  {x | (∀ r, ∑ i, x i * (A i).coeff r = u r + t*v r) ∧
    ∀ i, (A i).marked = true → x i ≤ 1}

def weight (A : I → Carry.Column m) (x : I → ℕ) : ℤ :=
  (-1 : ℤ) ^ ∑ i, (A i).marked.toNat * x i

end HookLean.Growth
