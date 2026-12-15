import HookMathlib.HookPolynomial
import HookMathlib.YoungDefs

/-!
# Indexing the two-layer arrays for the hook polynomial

Use the zero-based indices of `Hooks.Cell` on the first two axes.
The last axis distinguishes the trivial block of size `n-k` from
the sign block of size `k`.
-/

noncomputable section
namespace HookLean.Hooks

variable {d e n : ℕ}

/-- The even-numbered blocks of the paper have odd zero-based indices. -/
def mark {l : ℕ} (i : Fin l) : Bool := i.val % 2 == 1

def sliceSizes (n k : ℕ) (b : Bool) : ℕ := if b then k else n-k

instance instDecidableAllowed (u : Coordinates d) (R : Plan d n) : Decidable (allowed u R) := by
  unfold allowed
  infer_instance

/-- Choose a permutation and one allowed size for each sign block. -/
def allowedPlans (n : ℕ) (u : Coordinates d) : Finset (Plan d n) :=
  Finset.univ.filter (allowed u)

@[simp]
theorem mem_allowedPlans {u : Coordinates d} {R : Plan d n} :
    R ∈ allowedPlans n u ↔ allowed u R := by
  simp [allowedPlans]

/-- The signed character expansion with the indices of equation (1.1). -/
def expandedChar (n : ℕ) (u : Coordinates d) (g : Equiv.Perm (Fin n)) : ℤ :=
  ∑ R ∈ allowedPlans n u, sign u R * Young.youngChar mark (margin u R) g

/-- Signed array count with fixed size of the last sign block. -/
def matrixCoeff (n : ℕ) (u : Coordinates d) (v : Coordinates e) (k : ℕ) : ℤ :=
  ∑ R ∈ allowedPlans n u, ∑ S ∈ allowedPlans n v,
    sign u R * sign v S *
      (Young.count n mark mark id (margin u R) (margin v S) (sliceSizes n k) : ℤ)

end HookLean.Hooks
