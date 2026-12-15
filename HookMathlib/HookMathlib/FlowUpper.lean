import HookMathlib.RestrictionDefs

/-!
# At most 2r(r−1) free large entries

In each part of the bipartite graph mark the vertex of index zero.
Record every binary entry, and each crossing edge whose target is
unmarked. The divergence equations give all rows away from the two
marked vertices. At the end two entries remain. Their sum and difference
are determined by the degree and one more divergence.
-/

noncomputable section
namespace HookLean.Young.Flow
open scoped Classical

abbrev Data (r : ℕ) := Side r × Side r → ℕ

variable {r j : ℕ} {δ : Side (r+1) → ℤ}

theorem sum_side {s : ℕ} (F : Side s → ℕ) (b : Bool) :
    ∑ p, F p = ∑ i, F (b,i) + ∑ i, F (!b,i) := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · exact add_comm _ _
  · rfl

theorem row_split (M : Data (r+1)) (b : Bool) (i : Fin (r+1)) :
    rowSum M (b,i) = (∑ k, M ((b,i),(b,k))) +
      (M ((b,i),(!b,0)) + ∑ k : Fin r, M ((b,i),(!b,k.succ))) := by
  rw [rowSum, sum_side _ b, Fin.sum_univ_succ (fun k => M ((b,i),(!b,k)))]

theorem col_split (M : Data (r+1)) (b : Bool) (i : Fin (r+1)) :
    colSum M (b,i) = (∑ k, M ((b,k),(b,i))) +
      (M ((!b,0),(b,i)) + ∑ k : Fin r, M ((!b,k.succ),(b,i))) := by
  rw [colSum, sum_side _ b, Fin.sum_univ_succ (fun k => M ((!b,k),(b,i)))]

/-- A flow is uniquely determined by the two indicated groups of entries. -/
theorem ext_free {M N : Data (r+1)} (hM : IsFlow j δ M) (hN : IsFlow j δ N)
    (hs : ∀ b i k, M ((b,i),(b,k)) = N ((b,i),(b,k)))
    (hx : ∀ b i (k : Fin r), M ((b,i),(!b,k.succ)) = N ((b,i),(!b,k.succ))) :
    M = N := by
  have col (b : Bool) (i : Fin r) : colSum M (b,i.succ) = colSum N (b,i.succ) := by
    have h (k : Fin (r+1)) : M ((!b,k),(b,i.succ)) = N ((!b,k),(b,i.succ)) := by
      simpa only [Bool.not_not] using hx (!b) k i
    simp only [col_split, hs, h]
  have row (b : Bool) (i : Fin r) : rowSum M (b,i.succ) = rowSum N (b,i.succ) := by
    have h := (hM.div (b,i.succ)).trans (hN.div (b,i.succ)).symm
    rw [col b i] at h
    omega
  have away (b : Bool) (i : Fin r) : M ((b,i.succ),(!b,0)) = N ((b,i.succ),(!b,0)) := by
    simpa only [row_split, hs, hx, add_right_inj, add_left_inj] using row b i
  have total := hM.total.trans hN.total.symm
  rw [sum_side _ false, sum_side (rowSum N) false] at total
  simp only [Bool.not_false, Fin.sum_univ_succ, row] at total
  have div := (hM.div (false,0)).trans (hN.div (false,0)).symm
  have hc : ∀ i : Fin r, M ((true,i.succ),(false,0)) = N ((true,i.succ),(false,0)) :=
    away true
  have left : rowSum M (false,0) = rowSum N (false,0) ∧
      rowSum M (true,0) = rowSum N (true,0) := by
    simp only [col_split, hs, Bool.not_false, hc] at div
    have ht : rowSum M (true,0) + N ((true,0),(false,0)) =
        rowSum N (true,0) + M ((true,0),(false,0)) := by
      simp only [row_split, hs, hx]
      simp only [Bool.not_true]
      omega
    omega
  have allrow (b : Bool) (i : Fin (r+1)) : rowSum M (b,i) = rowSum N (b,i) := by
    cases i using Fin.cases with
    | zero => cases b; exact left.1; exact left.2
    | succ i => exact row b i
  funext p
  obtain ⟨⟨b,i⟩,⟨c,k⟩⟩ := p
  by_cases he : c = b
  · subst c; exact hs b i k
  · obtain rfl : c = !b := by cases c <;> cases b <;> simp_all
    cases k using Fin.cases with
    | zero => simpa only [row_split, hs, hx, add_right_inj, add_left_inj] using allrow b i
    | succ k => exact hx b i k

/-- The bounded part of an encoding has `2r²` binary entries. -/
abbrev Code (r j : ℕ) :=
  (Side (r+1) × Fin (r+1) → Fin 2) × (Side (r+1) × Fin r → Fin (j+1))

def encode (F : Flow (r+1) j δ) : Code r j :=
  (fun p => ⟨F.val (p.1,(p.1.1,p.2)),Nat.lt_succ_of_le (F.property.1.cap _ _ rfl)⟩,
   fun p => ⟨F.val (p.1,(!p.1.1,p.2.succ)),Nat.lt_succ_of_le (F.property.1.le_total _)⟩)

theorem encode_injective : Function.Injective (encode (δ := δ) (j := j)) := by
  intro F G h
  apply Subtype.ext
  apply ext_free F.property.1 G.property.1
  · exact fun b i k => congrArg (fun c : Code r j => (c.1 ((b,i),k)).val) h
  · exact fun b i k => congrArg (fun c : Code r j => (c.2 ((b,i),k)).val) h

/-- Uniform bound on every coefficient of the flow series. -/
theorem card_upper {s : ℕ} (hs : 0 < s) (j : ℕ) (δ : Side s → ℤ) :
    Nat.card (Flow s j δ) ≤ 2^(2*s*s) * (j+1)^(2*s*(s-1)) := by
  obtain _ | r := s
  · omega
  apply (Nat.card_le_card_of_injective encode (encode_injective (δ := δ) (j := j))).trans
  simp [Code, Side, Nat.card_eq_fintype_card, Fintype.card_prod]

end HookLean.Young.Flow
