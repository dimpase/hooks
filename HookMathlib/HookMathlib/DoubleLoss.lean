import HookMathlib.DoubleLossCounts
import HookMathlib.DoubleStrict
import HookMathlib.RestrictionFlows

/-!
# A small gap forces strictness, and the first leg beyond equality

The two consecutive deficits differ by the previously established
odd loss. The even loss is strictly larger, which gives strictness for
the second leg as well. For the partition with all four gaps equal,
the first deficit beyond equality is exactly `6m+3`.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram TauCeti

variable {n b m : ℕ} {μ : n.Partition} {p : Side 2}

private theorem full_succ (j : ℕ) :
    Nat.card (FullFlow 2 (j+1) 0) = Extremal.Q (j+1) + Extremal.Q j := by
  rw [Flow.card_succ (by decide), zero_flow_card, zero_flow_card]

private theorem before (hr : rank μ = 2) (hj : 2*m < n)
    (hg : ∀ q : Side 2, m ≤ gap (ofPartition μ) q) :
    hookValue μ μ (2*m) = Extremal.Q (2*m) := by
  have h : Separated 2 ((2*m+1)/2) μ := ⟨hr, fun q => le_trans (by omega) (hg q)⟩
  rw [hookValue, dite_eq_left hj, hook_flow_self μ hj h, zero_flow_card]

/-- The loss at the first odd leg outside the separated range for one small gap. -/
theorem one_small_gap_odd (μ : n.Partition) (p : Side 2) (hr : rank μ = 2)
    (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q)
    (hj : 2*m+1 < n) :
    kronecker μ μ (hookPartition n (2*m+1) hj) + (if p.2 = 0 then m+1 else 2*m+1) =
      Extremal.Q (2*m+1) := by
  have h := one_odd hr hj he hlarge
  rw [hookPair_succ, before hr (by omega) (lower_gaps he hlarge), full_succ,
    hookValue, dite_eq_left hj] at h
  omega

/-- A lower bound for the loss at the following even leg. -/
theorem one_small_gap_even (μ : n.Partition) (p : Side 2) (hr : rank μ = 2)
    (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q)
    (hj : 2*m+2 < n) :
    kronecker μ μ (hookPartition n (2*m+2) hj) + (if p.2 = 0 then 1 else 2) ≤
      Extremal.Q (2*m+2) := by
  have h := one_even hr hj he hlarge
  have ho : 2*m+1 < n := by omega
  have hprev := one_small_gap_odd μ p hr he hlarge ho
  rw [hookPair_succ, full_succ, hookValue, hookValue, dite_eq_left hj, dite_eq_left ho] at h
  change kronecker μ μ (hookPartition n (2*m+1+1) hj) + (if p.2 = 0 then 1 else 2) ≤
    Extremal.Q (2*m+1+1)
  split_ifs at * <;> omega

/-- The strict deficit used in the necessity argument for Theorem 1.4. -/
theorem one_small_gap (μ : n.Partition) (p : Side 2) (hr : rank μ = 2)
    (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q)
    (hb : b = 2*m+1 ∨ b = 2*m+2) (hj : b < n) :
    kronecker μ μ (hookPartition n b hj) < Extremal.Q b := by
  rcases hb with rfl | rfl
  · have h := one_small_gap_odd μ p hr he hlarge hj
    split at h <;> omega
  · have h := one_small_gap_even μ p hr he hlarge hj
    split at h <;> omega

/-- The first leg beyond equality for the partition with four equal gaps. -/
theorem first_beyond (μ : n.Partition) (hr : rank μ = 2)
    (hg : ∀ p : Side 2, gap (ofPartition μ) p = m) (hj : 2*m+1 < n) :
    kronecker μ μ (hookPartition n (2*m+1) hj) + (6*m+3) = Extremal.Q (2*m+1) := by
  have h := all_odd hr hj hg
  rw [hookPair_succ, before hr (by omega) (fun p => (hg p).ge), full_succ, hookValue,
    dite_eq_left hj] at h
  omega

end HookLean.Young.Loss
