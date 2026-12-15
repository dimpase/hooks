import HookMathlib.FlowSeriesCount

/-!
# Finite expansions of the generating function

A cutoff at degree `a` in each geometric factor gives an ordinary
polynomial over the Laurent ring. Its coefficients through degree `a`
agree with the infinite series, without any convergence hypothesis.
-/

noncomputable section
namespace HookLean.Young.FlowSeries
open PowerSeries Finset

variable {r a j : ℕ}

/-- The product after replacing each inverse by its first `a+1` terms. -/
def phiPoly (r a : ℕ) : Polynomial (Laurent r) :=
  (1 + Polynomial.X)^(2*r-1) *
    (∏ e : Edge r with e.1.1 = e.2.1 ∧ e.1 ≠ e.2,
      (1 + Polynomial.C (ratio e) * Polynomial.X)) *
    (∏ e : Edge r with e.1.1 ≠ e.2.1,
      ∑ i ∈ range (a+1), (Polynomial.C (ratio e) * Polynomial.X)^i)

theorem coeff_geometric_cut (e : Edge r) (hj : j ≤ a) :
    coeff j (∑ i ∈ range (a+1), arrow e ^ i) = coeff j (geometric e) := by
  simp only [arrow, map_sum, mul_pow, ← map_pow, coeff_C_mul_X_pow,
    sum_ite_eq, mem_range, Nat.lt_succ_of_le hj, ↓reduceIte, coeff_geometric]

private theorem coeff_cut_product (s : Finset (Edge r)) (hj : j ≤ a) :
    coeff j (∏ e ∈ s, ∑ i ∈ range (a+1), arrow e ^ i) =
      coeff j (∏ e ∈ s, geometric e) := by
  rw [coeff_prod, coeff_prod]
  refine sum_congr rfl fun M hM => prod_congr rfl fun e he => coeff_geometric_cut e ?_
  exact (single_le_sum (f := fun e => M e) (fun _ _ => Nat.zero_le _) he).trans
    ((mem_finsuppAntidiag.mp hM).1.trans_le hj)

/-- Truncating the geometric factors is exact through the requested degree. -/
theorem coeff_phiPoly (r : ℕ) (hj : j ≤ a) :
    (phiPoly r a).coeff j = coeff j (phi r) := by
  rw [← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [phiPoly, map_mul, map_pow, map_add, map_one, map_prod, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  rw [phi, coeff_mul, coeff_mul]
  refine sum_congr rfl fun p hp => congrArg (_ * ·) (coeff_cut_product _ ?_)
  have h := mem_antidiagonal.mp hp
  omega

/-- Equivalently, the two products agree as truncated series. -/
theorem trunc_phiPoly (r a : ℕ) :
    trunc (a+1) (phiPoly r a : Series r) = trunc (a+1) (phi r) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_trunc, coeff_trunc, Polynomial.coeff_coe]
  split
  · exact coeff_phiPoly r (by omega)
  · rfl

theorem extract_phiPoly (δ : Side r → ℤ) (hj : j ≤ a) :
    ((phiPoly r a).coeff j).coeff δ = Nat.card (Flow r j δ) := by
  rw [coeff_phiPoly r hj]
  exact extract_phi _ _

end HookLean.Young.FlowSeries
