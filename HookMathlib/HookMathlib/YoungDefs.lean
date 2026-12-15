import HookMathlib.ArrayDefs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Fixed ordered block partitions

A coloring is an ordered partition of the ground set. A fixed coloring
contributes the product of the signs in its marked fibers. This gives a
pointwise formula for the signed Young character, including zero-size blocks.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {n : ℕ} {I : Type}

abbrev Fiber (f : Fin n → I) (i : I) := {x // f x = i}

/-- The permutation induced on a single block of a fixed coloring. -/
def fiberPerm (f : Fin n → I) (g : Perm (Fin n)) (h : ∀ x, f (g x) = f x) (i : I) :
    Perm (Fiber f i) :=
  g.subtypePerm (p := fun x => f x = i) (fun x => by rw [h x])

variable [Fintype I] [DecidableEq I]

abbrev Coloring (n : ℕ) (r : I → ℕ) :=
  {f : Fin n → I // ∀ i, Fintype.card (Fiber f i) = r i}

def weight (f : Fin n → I) (s : I → Bool) (g : Perm (Fin n)) : ℤ :=
  if h : ∀ x, f (g x) = f x then
    ∏ i, if s i then (Perm.sign (fiberPerm f g h i) : ℤ) else 1
  else 0

def youngChar (s : I → Bool) (r : I → ℕ) (g : Perm (Fin n)) : ℤ :=
  ∑ f : Coloring n r, weight f.val s g

end HookLean.Young
