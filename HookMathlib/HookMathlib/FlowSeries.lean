import HookMathlib.FlowSeriesTrunc
import HookMathlib.RestrictionFlows

/-!
# Proposition 7.2 in generating function form

For a fixed excess vector the series counts positive flows. Restoring
one diagonal factor gives the two consecutive multiplicities in the
restriction formula. The finite product needs no geometric terms past
the largest requested degree.
-/

noncomputable section
namespace HookLean.Young
open PowerSeries FlowSeries

variable {r j a n : ℕ}

theorem FlowSeries.extract_full (hr : 0 < r) (j : ℕ) (δ : Side r → ℤ) :
    extract j δ ((1+X) * phi r) = Nat.card (FullFlow r j δ) := by
  cases j with
  | zero =>
    rw [extract, add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, Flow.card_zero]
    exact extract_phi _ _
  | succ j =>
    rw [extract, add_mul, one_mul, map_add, coeff_succ_X_mul, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Flow.card_succ hr, Nat.cast_add]
    exact congrArg₂ (· + ·) (extract_phi _ _) (extract_phi _ _)

theorem hookPair_flow_series (μ ν : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r a μ) (hν : Separated r a ν) :
    hookPair μ ν j = FlowSeries.extract j (delta r μ ν) ((1+X)*phi r) := by
  rw [extract_full (hμ.rank ▸ rank_pos μ (by omega))]
  exact hookPair_full μ ν hj (hμ.mono ha) (hν.mono ha)

theorem hookPair_flow_series_self (μ : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r ((a+1)/2) μ) :
    hookPair μ μ j = FlowSeries.extract j 0 ((1+X)*phi r) := by
  rw [extract_full (hμ.rank ▸ rank_pos μ (by omega))]
  exact hookPair_full_self μ hj (hμ.mono (by omega))

/-- **Proposition 7.2** for separated diagrams, with `[t^j x^Δ]` applied
directly to the product of formal power series. -/
theorem hook_flow_series (μ ν : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r a μ) (hν : Separated r a ν) :
    (kronecker μ ν (hookPartition n j hj) : ℤ) = FlowSeries.extract j (delta r μ ν) (phi r) := by
  rw [extract_phi, hook_flow μ ν hj (hμ.mono ha) (hν.mono ha)]

/-- **Proposition 7.2** at zero excess under the improved half-gap bound. -/
theorem hook_flow_series_self (μ : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r ((a+1)/2) μ) :
    (kronecker μ μ (hookPartition n j hj) : ℤ) = FlowSeries.extract j 0 (phi r) := by
  rw [extract_phi, hook_flow_self μ hj (hμ.mono (by omega))]

theorem hook_flow_poly (μ ν : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r a μ) (hν : Separated r a ν) :
    (kronecker μ ν (hookPartition n j hj) : ℤ) = ((phiPoly r a).coeff j).coeff (delta r μ ν) := by
  rw [coeff_phiPoly r ha]
  exact hook_flow_series μ ν hj ha hμ hν

theorem hook_flow_poly_self (μ : n.Partition) (hj : j < n) (ha : j ≤ a)
    (hμ : Separated r ((a+1)/2) μ) :
    (kronecker μ μ (hookPartition n j hj) : ℤ) = ((phiPoly r a).coeff j).coeff 0 := by
  rw [coeff_phiPoly r ha]
  exact hook_flow_series_self μ hj ha hμ

end HookLean.Young
