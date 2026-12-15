import HookLean.Paired
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# The summation indices in the signed Young expansion

The two blocks attached to a diagonal box have labels `false` (trivial)
and `true` (sign). The latter block may be empty. Bounding a cell by the
total size makes the array type finite without imposing an extra restriction
on the prescribed margins.
-/

noncomputable section

namespace HookLean.Young
open Paired

abbrev Block (a : Axis) := Fin a.length × Bool
abbrev Choice (a : Axis) := (i : Fin a.length) → Fin ((a.get i).2 + 1)

def margin (a : Axis) (k : Choice a) (i : Block a) : ℕ :=
  if i.2 then (k i.1).val else (a.get i.1).1 + (a.get i.1).2 + 1 - (k i.1).val

def hookSign (a : Axis) (k : Choice a) : ℤ :=
  (-1 : ℤ) ^ (∑ i, ((a.get i).2 - (k i).val))

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The three families of plane sums and the sign-cell capacities. -/
def Admissible {n : ℕ} (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) (x : I × J × K → Fin (n+1)) : Prop :=
  (∀ i, ∑ j, ∑ k, (x (i,j,k)).val = r i) ∧
  (∀ j, ∑ i, ∑ k, (x (i,j,k)).val = v j) ∧
  (∀ k, ∑ i, ∑ j, (x (i,j,k)).val = w k) ∧
  (∀ p, marked (s p.1, t p.2.1, u p.2.2) = true → (x p).val ≤ 1)

open scoped Classical in
/-- The number `N(R,S,T)` of Proposition 3.1. -/
def count (n : ℕ) (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) : ℕ :=
  Fintype.card {x : I × J × K → Fin (n+1) // Admissible s t u r v w x}

end HookLean.Young
