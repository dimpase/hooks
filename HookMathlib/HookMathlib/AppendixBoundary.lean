import HookMathlib.AppendixHooks
import HookMathlib.AppendixDegreeLog

/-!
# Logarithmic changes along the new hook in Appendix A.1

The total of the increases along each arm is the old diagram size.
Each affected factor was at least `T-u` before the increase.
-/

namespace HookLean.Appendix
open YoungDiagram Finset

theorem boundary_pos (T : ℕ) (f : ℕ → ℕ) : 0 < boundary T f := by
  apply prod_pos
  intro i hi
  have := mem_range.mp hi
  omega

theorem L_boundary (T : ℕ) (f : ℕ → ℕ) :
    L (boundary T f) = ∑ i ∈ range T, L (T-i+f i) := by
  unfold L boundary
  rw [Nat.cast_prod, Real.log_prod]
  intro i hi
  have := mem_range.mp hi
  exact ne_of_gt (Nat.cast_pos.mpr (by omega))

private theorem boundary_gap (T B : ℕ) (f : ℕ → ℕ) (hB : 0 < B)
    (h : ∀ i < T, 0 < f i → B ≤ T-i) :
    0 ≤ L (boundary T f) - F T ∧ L (boundary T f) - F T ≤ (∑ i ∈ range T, f i : ℕ) / (B:ℝ) := by
  have hz : boundary T (fun _ => 0) = T.factorial := by
    rw [boundary, ← Nat.descFactorial_self T, Nat.descFactorial_eq_prod_range]
    simp
  rw [F, ← hz, L_boundary, L_boundary, ← sum_sub_distrib, Nat.cast_sum, sum_div]
  simp only [add_zero]
  constructor
  · refine sum_nonneg fun i hi => (log_gap _ _ (by have := mem_range.mp hi; omega)).1
  · refine sum_le_sum fun i hi => ?_
    rcases Nat.eq_zero_or_pos (f i) with he | hp
    · simp [he]
    have hi' := mem_range.mp hi
    exact (log_gap _ _ (by omega)).2.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (Nat.cast_le.mpr (h i hi' hp)))

theorem boundary_log_rows (D : YoungDiagram) (t T : ℕ) (h : D.card < T) (ht : T-1 ≤ t) :
    0 ≤ L (boundary t D.rowLen) - F t ∧
    L (boundary t D.rowLen) - F t ≤ (D.card:ℝ)/(T-D.card:ℕ) := by
  have hh := height_le D
  have hs := D.card_eq_sum_range_rowLen (show D.colLen 0 ≤ t by omega)
  have he := boundary_gap t (T-D.card) D.rowLen (by omega) (by
    intro i _ hi
    have := rowLen_pos_iff.mp hi
    omega)
  rwa [← hs] at he

theorem boundary_log_cols (D : YoungDiagram) (T : ℕ) (h : D.card < T) :
    0 ≤ L (boundary T D.colLen) - F T ∧
    L (boundary T D.colLen) - F T ≤ (D.card:ℝ)/(T-D.card:ℕ) := by
  have he := boundary_log_rows D.transpose T T (by rwa [card_transpose]) (by omega)
  rwa [show D.transpose.rowLen = D.colLen from funext (rowLen_transpose D), card_transpose] at he

/-- Bound on the error from the two boundary products. -/
theorem padded_log_gap {u : ℕ} (ρ : Nat.Partition u) (T : ℕ) (h : u < T) :
    0 ≤ L (degree ρ) + F (2*T+u) - 2*F T - F u - L 2 - L (degree (padded ρ T h)) ∧
    L (degree ρ) + F (2*T+u) - 2*F T - F u - L 2 - L (degree (padded ρ T h)) ≤
      2*((u:ℝ)/(T-u:ℕ)) := by
  have hT : 0 < T := by omega
  have hD : (ofPartition ρ).card < T := by rwa [card_ofPartition]
  have h₁ := boundary_log_rows (ofPartition ρ) (T-1) T hD le_rfl
  have h₂ := boundary_log_cols (ofPartition ρ) T hD
  rw [card_ofPartition] at h₁ h₂
  have h₃ := L_degree (padded ρ T h)
  conv at h₃ =>
    lhs
    rhs
    rw [padded, ofPartition_toPartition, hooks_frame]
  rw [L_mul (mul_pos (mul_pos (by decide) hT) (boundary_pos ..))
      (mul_pos (boundary_pos ..) (hooks_positive _)),
    L_mul (mul_pos (by decide) hT) (boundary_pos ..), L_mul (by decide) hT,
    L_mul (boundary_pos ..) (hooks_positive _)] at h₃
  have ht := F_succ (T-1)
  rw [Nat.sub_add_cancel hT] at ht
  constructor <;> linarith only [h₁, h₂, h₃, ht, L_degree ρ]

end HookLean.Appendix
