import HookMathlib.SemigroupProduct

/-!
# The semigroup inequality for Kronecker coefficients

The dimension of the orbit polynomial space is the complex Specht
multiplicity. Joining columns of tableaux multiplies their orbit
polynomials. A nonzero polynomial from the second space therefore gives
a linear injection from the first space to that of the componentwise sum.
-/

namespace HookLean.Semigroup
open Young

variable {n m : ℕ}

/-- Manivel's semigroup inequality, in the form used in §8. -/
theorem monotone {μ ν ξ : Nat.Partition n} {α β γ : Nat.Partition m}
    {ρ σ τ : Nat.Partition (n+m)} (hμ : Adds μ α ρ) (hν : Adds ν β σ) (hξ : Adds ξ γ τ)
    (h : 0 < kronecker α β γ) :
    kronecker μ ν ξ ≤ kronecker ρ σ τ := by
  rw [← space_dimension] at h
  rw [← space_dimension, ← space_dimension ρ σ τ]
  exact finrank_le_of_products h (space_mul hμ hν hξ)

/-- Explicit componentwise sum on all three arguments. -/
theorem monotone_plus (μ ν ξ : Nat.Partition n) (α β γ : Nat.Partition m)
    (h : 0 < kronecker α β γ) :
    kronecker μ ν ξ ≤ kronecker (plus μ α) (plus ν β) (plus ξ γ) :=
  monotone (adds_plus μ α) (adds_plus ν β) (adds_plus ξ γ) h

end HookLean.Semigroup
