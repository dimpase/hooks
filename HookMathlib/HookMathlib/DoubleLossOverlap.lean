import HookMathlib.DoubleLossSlide
import HookMathlib.DoubleLossTranspose
import HookMathlib.LossShift

/-!
# One overlapping row or column

Shifting the first row of both diagrams increases LR coefficients.
At odd degree, a contributing content and its conjugate must each have
first row of length exactly `m+1`, so both coefficients are unchanged.
This compares a skew summand with the matrix count without an appeal to
skew Jacobi–Trudi. Conjugation handles the column version.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram Finset

variable {n k m j : ℕ} {μ : n.Partition} {α : k.Partition}

private theorem value_slide_le (μ : n.Partition) (α : k.Partition) (j : ℕ) :
    value j μ α ≤ value j (slide μ) (slide α) :=
  sum_le_sum fun β _ => Nat.mul_le_mul
    (lr_shift_le (slide_shifted μ) (slide_shifted α) β)
    (lr_shift_le (slide_shifted μ) (slide_shifted α) β.conjugate)

private theorem shifted_width (hn : n = k+j) {β : j.Partition}
    (h : lr (slide μ) (slide α) β ≠ 0) :
    (ofPartition μ).rowLen 0 - (ofPartition α).rowLen 0 ≤ (ofPartition β).rowLen 0 := by
  have he {a b : ℕ} {D : a.Partition} {A : b.Partition} (hs : a = b+j)
      (hl : lr D A β ≠ 0) :
      (ofPartition D).rowLen 0 - (ofPartition A).rowLen 0 ≤ (ofPartition β).rowLen 0 := by
    subst a
    exact lr_row hl _
  have hw := he (by omega) h
  rw [(slide_shifted μ).1, (slide_shifted α).1] at hw
  omega

private theorem value_slide_eq (hn : n = k+(2*m+1))
    (hp : (ofPartition μ).rowLen 0 - (ofPartition α).rowLen 0 = m+1) :
    value (2*m+1) μ α = value (2*m+1) (slide μ) (slide α) := by
  refine sum_congr rfl fun β _ => ?_
  by_cases hz : lr (slide μ) (slide α) β * lr (slide μ) (slide α) β.conjugate = 0
  · exact le_antisymm (Nat.mul_le_mul
      (lr_shift_le (slide_shifted μ) (slide_shifted α) β)
      (lr_shift_le (slide_shifted μ) (slide_shifted α) β.conjugate))
      (hz.trans_le (Nat.zero_le _))
  have h₁ := shifted_width hn (left_ne_zero_of_mul hz)
  have h₂ := shifted_width hn (right_ne_zero_of_mul hz)
  rw [ofPartition_conjugate, rowLen_transpose] at h₂
  have hs := (ofPartition β).rowLen_zero_add_colLen_zero_le
  rw [card_ofPartition] at hs
  rw [lr_shift_eq (slide_shifted μ) (slide_shifted α) β (by omega),
    lr_shift_eq (slide_shifted μ) (slide_shifted α) β.conjugate
      (by rw [ofPartition_conjugate, rowLen_transpose]; omega)]

private theorem row_compare (h : Intact m (ofPartition μ) (ofPartition α)) (hn : n = k+j)
    (hg : m ≤ gap (ofPartition μ) (false,(0 : Fin 2)))
    (he : gap (ofPartition μ) (false,(0 : Fin 2)) <
      removed (ofPartition μ) (ofPartition α) (false,(0 : Fin 2)))
    (hs : ∀ p : Side 2, p ≠ (false,0) →
      removed (ofPartition μ) (ofPartition α) p ≤ gap (ofPartition μ) p) :
    value j μ α ≤ Nat.card (CommonTable 2 μ μ α) ∧
      (j = 2*m+1 → value j μ α = Nat.card (CommonTable 2 μ μ α)) := by
  have ht : value j (slide μ) (slide α) = Nat.card (CommonTable 2 μ μ α) := by
    rw [value_eq_table (by omega) (h.slide_within (slide_shifted μ) (slide_shifted α) hg hs)]
    unfold CommonTable
    rw [h.slide_removed (slide_shifted μ) (slide_shifted α)]
  rw [← ht]
  refine ⟨value_slide_le _ _ _, ?_⟩
  rintro rfl
  apply value_slide_eq hn
  change removed (ofPartition μ) (ofPartition α) (false,(0 : Fin 2)) = m+1
  exact le_antisymm (h.small _) (Nat.succ_le_of_lt (hg.trans_lt he))

def Sparse (D A : YoungDiagram) : Prop :=
  ∀ p q : Side 2, gap D p < removed D A p → gap D q < removed D A q → p = q

theorem sparse_odd (h : Intact m (ofPartition μ) (ofPartition α))
    (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p) (hn : n = k + (2*m+1)) :
    Sparse (ofPartition μ) (ofPartition α) := by
  intro p q hp hq
  by_contra hpq
  have ht := card_add_removed h.outer h.inner h.le
  rw [card_ofPartition, card_ofPartition] at ht
  have hs := sum_le_sum_of_subset (f := removed (ofPartition μ) (ofPartition α))
    (subset_univ {p,q})
  rw [sum_pair hpq] at hs
  have := hg p
  have := hg q
  omega

theorem sparse_one (h : Intact m (ofPartition μ) (ofPartition α)) {p : Side 2}
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) :
    Sparse (ofPartition μ) (ofPartition α) := by
  have he (q : Side 2) (hq : gap (ofPartition μ) q < removed (ofPartition μ) (ofPartition α) q) :
      q = p := by
    by_contra hne
    have := hlarge q hne
    have := h.small q
    omega
  exact fun q t hq ht => (he q hq).trans (he t ht).symm

theorem value_compare (h : Intact m (ofPartition μ) (ofPartition α)) (hn : n = k+j)
    (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p)
    (hs : Sparse (ofPartition μ) (ofPartition α)) :
    value j μ α ≤ Nat.card (CommonTable 2 μ μ α) ∧
      (j = 2*m+1 → value j μ α = Nat.card (CommonTable 2 μ μ α)) := by
  by_cases hsep : ∀ p : Side 2, removed (ofPartition μ) (ofPartition α) p ≤ gap (ofPartition μ) p
  · have he := value_eq_table hn (show Within 2 (ofPartition μ) (ofPartition α) from
      ⟨h.outer,h.le,hsep⟩)
    exact ⟨he.le,fun _ => he⟩
  push Not at hsep
  obtain ⟨⟨b,i⟩,he⟩ := hsep
  have hi : i = 0 := by
    by_contra hh
    have : i = 1 := by omega
    subst i
    exact he.not_ge (h.fits b).1
  subst i
  cases b
  · exact row_compare h hn (hg _) he fun p hp => le_of_not_gt (fun hl => hp (hs _ _ hl he))
  · rw [← value_transpose hn, ← table_card_conjugate]
    refine row_compare h.conjugate hn ?_ ?_ ?_
    · rw [gap_turn]
      exact hg _
    · rw [gap_turn, removed_turn]
      exact he
    · intro p hp
      rw [gap_turn, removed_turn]
      apply le_of_not_gt
      intro hlt
      apply hp
      exact turn.injective (hs _ _ hlt he)

end HookLean.Young.Loss
