import HookMathlib.DoubleLossOverlap
import HookMathlib.LossMiddle
import HookMathlib.LossStars

/-!
# The deficits for consecutive hooks

At odd degree an overlap costs nothing, leaving precisely the invalid
stars to account for. At even degree the stars alone give the required
lower bound. When every gap equals `m`, the unique removal crossing the
square restores one term at degree `2m+1`.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram Finset
open scoped Classical

variable {n j m : ℕ} {μ : n.Partition} {p : Side 2}

theorem lower_gaps (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) :
    ∀ q : Side 2, m ≤ gap (ofPartition μ) q := by
  intro q
  by_cases h : q = p
  · rw [h,he]
  · have := hlarge q h
    omega

private theorem missing_zero (hr : rank μ = 2) (hj : j ≤ 2*m+2)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) :
    ∑ α : Missing j μ, value j μ α.val = 0 := by
  refine sum_eq_zero fun α _ => False.elim ?_
  let q : Side 2 := (!p.1,1)
  have hne : q ≠ p := by
    intro he
    have he' : (!p.1) = p.1 := congrArg Prod.fst he
    cases hp : p.1 <;> simp [hp] at he'
  have hg := hlarge q hne
  rw [show q = (!p.1,1) by rfl, second_gap hr] at hg
  have hq : line (ofPartition α.val) q ≤ 1 := by
    have hc := α.property.2
    unfold q line
    split
    · exact le_of_not_gt (mt mem_iff_lt_colLen.mpr hc)
    · exact le_of_not_gt (mt mem_iff_lt_rowLen.mpr hc)
  have hrem := removed_le_card α.property.1 q
  rw [card_ofPartition, card_ofPartition, removed] at hrem
  unfold q at hq hrem
  omega

private theorem missing_one (hr : rank μ = 2) (hj : 2*m+1 < n)
    (hg : ∀ p : Side 2, gap (ofPartition μ) p = m) :
    ∑ α : Missing (2*m+1) μ, value (2*m+1) μ α.val = 1 := by
  have hline (b : Bool) : line (ofPartition μ) (b,(1 : Fin 2)) = m+2 := by
    have he := hg (b,1)
    rw [second_gap hr] at he
    have := rank_le_line hr (b,1)
    omega
  obtain ⟨α,hα,hu⟩ := missing_unique hr (m := m) (hline false) (hline true)
  let a : Missing (2*m+1) μ := ⟨α,hα⟩
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · have hn : n = n-(2*m+1)+(2*m+1) := by omega
    apply Nat.cast_injective (R := ℂ)
    rw [value_cast hn, middle_skew_pair hn (hline false) (hline true) a.property.1 a.property.2,
      Nat.cast_one]
  · exact fun b _ hb => (hb (Subtype.ext (hu _ b.property))).elim

private theorem odd_tables (hr : rank μ = 2) (hj : 2*m+1 < n)
    (hg : ∀ q : Side 2, m ≤ gap (ofPartition μ) q) :
    hookPair μ μ (2*m+1) + Nat.card (Dropped m (2*m+1) μ) =
      (Nat.card (FullFlow 2 (2*m+1) 0) : ℤ) +
        ∑ α : Missing (2*m+1) μ, (value (2*m+1) μ α.val : ℤ) := by
  have hm : (2*m+1+1)/2 ≤ m+1 := by omega
  have hs : (∑ α : Active m (2*m+1) μ, value (2*m+1) μ α.val) =
      ∑ α : Active m (2*m+1) μ, Nat.card (CommonTable 2 μ μ α.val) := by
    refine sum_congr rfl fun α _ => ?_
    exact (value_compare α.property (by omega) hg
      (sparse_odd α.property hg (by omega))).2 rfl
  rw [hookPair_parts hj hr hm, full_split hj hg hr hm, hs, Nat.cast_add, Nat.cast_add,
    ← Nat.cast_sum]
  abel

/-- Exact odd deficit in the one-small-gap table in Section 10. -/
theorem one_odd (hr : rank μ = 2) (hj : 2*m+1 < n)
    (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) :
    hookPair μ μ (2*m+1) + ((if p.2 = 0 then m+1 else 2*m+1 : ℕ) : ℤ) =
      Nat.card (FullFlow 2 (2*m+1) 0) := by
  have h := odd_tables hr hj (lower_gaps he hlarge)
  rw [dropped_one he hlarge, bad_odd_card, ← Nat.cast_sum, missing_zero hr (by omega) hlarge,
    Nat.cast_zero, add_zero] at h
  exact h

/-- Even deficit bound in the one-small-gap table in Section 10. -/
theorem one_even (hr : rank μ = 2) (hj : 2*m+2 < n)
    (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) :
    hookPair μ μ (2*m+2) + ((if p.2 = 0 then m+2 else 2*m+3 : ℕ) : ℤ) ≤
      Nat.card (FullFlow 2 (2*m+2) 0) := by
  have hg := lower_gaps he hlarge
  have hm : (2*m+2+1)/2 ≤ m+1 := by omega
  have hs : (∑ α : Active m (2*m+2) μ, value (2*m+2) μ α.val) ≤
      ∑ α : Active m (2*m+2) μ, Nat.card (CommonTable 2 μ μ α.val) := by
    refine sum_le_sum fun α _ => ?_
    exact (value_compare α.property (by omega) hg (sparse_one α.property hlarge)).1
  rw [hookPair_parts hj hr hm, full_split hj hg hr hm, dropped_one he hlarge,
    missing_zero hr le_rfl hlarge]
  have := bad_even_card m p
  omega

/-- The four small gaps lose `6m+4` stars and gain one central removal. -/
theorem all_odd (hr : rank μ = 2) (hj : 2*m+1 < n)
    (hg : ∀ p : Side 2, gap (ofPartition μ) p = m) :
    hookPair μ μ (2*m+1) + (6*m+3 : ℕ) = Nat.card (FullFlow 2 (2*m+1) 0) := by
  have h := odd_tables hr hj (fun p => (hg p).ge)
  rw [dropped_all hg, badAny_odd_card, ← Nat.cast_sum, missing_one hr hj hg] at h
  omega

end HookLean.Young.Loss
