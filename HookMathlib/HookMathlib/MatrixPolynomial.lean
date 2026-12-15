import HookMathlib.Orbit
import HookMathlib.MatrixSplit

/-!
# The signed sums in the hook polynomial

For the first two axes sum the fixed-margin identities with the two
determinant signs and the two hook signs. The third axis has one sign
block of size `k`. Its size indexes the coefficient of `X^k`.
-/

noncomputable section
namespace HookLean.Hooks

open Polynomial
variable {d e : ℕ}

/-- Group the witnesses by the two signed plans. The outer indices
distinguish different plans even if the margins agree. -/
theorem sum_witnesses (n : ℕ) (u : Coordinates d) (v : Coordinates e)
    {A : Type*} [AddCommMonoid A] (F : Witness d e n → A) :
    (∑ x ∈ witnesses n u v, F x) =
      ∑ R ∈ allowedPlans n u, ∑ S ∈ allowedPlans n v,
        ∑ M ∈ matrices n (margin u R) (margin v S), F (R,S,M) := by
  classical
  simp only [witnesses, allowedPlans, matrices, Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Plan e n) (α₂ := BoundedTable d e n)]
  simp_rw [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun R _ =>
    Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun M _ => ?_
  have htab : table (R,S,M) = entries M := rfl
  by_cases hr : allowed u R <;> by_cases hs : allowed v S <;>
    simp [hr, hs, htab]

/-- The matrix factors record the upper-layer generating function for all
signed pairs of plans. -/
theorem witnesses_polynomial (n : ℕ) (u : Coordinates d) (v : Coordinates e) :
    series (n+1) (matrixCoeff n u v) =
      ∑ x ∈ witnesses n u v, C (epsilon u v x) * ∏ p, factor p (table x p) := by
  rw [sum_witnesses, series]
  unfold matrixCoeff
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro R _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  change _ = ∑ M ∈ matrices n (margin u R) (margin v S),
    C (sign u R * sign v S) * ∏ p, factor p (entries M p)
  rw [← Finset.mul_sum, ← matrices_polynomial]
  simp only [series, map_mul, Finset.mul_sum, mul_assoc]

/-- Evaluating the character pairing at the sign block of size `k`
computes the corresponding coefficient before division by `1 + X`. -/
theorem sum_expandedChar (n : ℕ) (u : Coordinates d) (v : Coordinates e) (k : ℕ)
    (hu : ∀ R ∈ allowedPlans n u, ∑ i, margin u R i = n) :
    (∑ g : Equiv.Perm (Fin n),
      expandedChar n u g * expandedChar n v g * Young.youngChar id (sliceSizes n k) g) =
      (n.factorial : ℤ) * matrixCoeff n u v k := by
  unfold expandedChar matrixCoeff
  simp_rw [Finset.sum_mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro R hR
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  calc
    _ = sign u R * sign v S * ∑ g : Equiv.Perm (Fin n),
          Young.youngChar mark (margin u R) g * Young.youngChar mark (margin v S) g *
            Young.youngChar id (sliceSizes n k) g := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ = _ := by
      rw [Young.signed_orbit_count _ _ _ _ _ _ _ (hu R hR)]
      ac_rfl

end HookLean.Hooks
