import HookMathlib.Growth
import HookMathlib.GrowthCounts
import HookMathlib.Correctness
import HookMathlib.Transpose

/-!
# From affine fibers to Kronecker coefficients

The bridge applies to arbitrary families of partitions whose axes are
affine on a common tail. For the row and column family, the maximum of
the three explicit cutoffs suffices. No positivity conditions on the
direction triples occur.
-/

noncomputable section
namespace HookLean.Growth
open Young Paired

private theorem axis_empty (μ : Nat.Partition 0) : Young.axis μ = [] := by
  have hs := size_axis μ
  cases he : Young.axis μ with
  | nil => rfl
  | cons x xs =>
    rw [he, size, List.map_cons, List.sum_cons] at hs
    omega

/-- The degree-zero convention also agrees with the executable signed formula. -/
theorem signedFormula_all {n : ℕ} (μ ν ξ : Nat.Partition n) :
    signedFormula (Young.axis μ) (Young.axis ν) (Young.axis ξ) n = (kronecker μ ν ξ : ℤ) := by
  by_cases hn : n = 0
  · subst n
    rw [axis_empty, axis_empty, axis_empty,
      show ξ = Nat.Partition.indiscrete 0 from Subsingleton.elim ..,
      kronecker_indiscrete, ite_eq_left (Subsingleton.elim μ ν)]
    decide +kernel
  · exact Young.signedFormula_correct μ ν ξ hn

/-- A single choice of affine axes and common starting point suffices. -/
theorem kronecker_paths_qp {n : ℕ → ℕ}
    (μ ν ξ : (t : ℕ) → Nat.Partition (n t)) (s : ℕ) (p q r : Path)
    (hμ : ∀ t, Young.axis (μ (s+t)) = eval p t)
    (hν : ∀ t, Young.axis (ν (s+t)) = eval q t)
    (hξ : ∀ t, Young.axis (ξ (s+t)) = eval r t) :
    EventuallyQP (fun t => (kronecker (μ t) (ν t) (ξ t) : ℤ)) := by
  apply EventuallyQP.of_shift s
  refine (signedFormula_qp p q r (fun t => n (s+t))
    (fun t => by rw [← hμ, size_axis])
    (fun t => by rw [← hν, size_axis])
    (fun t => by rw [← hξ, size_axis])).congr ?_
  intro t
  rw [← hμ, ← hν, ← hξ, signedFormula_all]

variable {l a z : ℕ}
  (μ ν ρ : Nat.Partition l) (α β γ : Nat.Partition a) (ζ ξ η : Nat.Partition z)

/-- The coefficients in the Pak–Panova family, viewed as integers. -/
def family (t : ℕ) : ℤ :=
  kronecker (growing μ α ζ t) (growing ν β ξ t) (growing ρ γ η t)

/-- **Theorem 5.3**. Simultaneous row and column growth yields an eventual
quasipolynomial, without either positivity assumption. -/
theorem family_qp : EventuallyQP (family μ ν ρ α β γ ζ ξ η) := by
  let s := max (max (cutoff μ α ζ) (cutoff ν β ξ)) (cutoff ρ γ η)
  exact kronecker_paths_qp (n := fun t => l + t*a + t*z)
    (growing μ α ζ) (growing ν β ξ) (growing ρ γ η) s
    (path μ α ζ s) (path ν β ξ s) (path ρ γ η s)
    (growing_axis_of_le μ α ζ ((le_max_left ..).trans (le_max_left ..)))
    (growing_axis_of_le ν β ξ ((le_max_right ..).trans (le_max_left ..)))
    (growing_axis_of_le ρ γ η (le_max_right ..))

end HookLean.Growth
