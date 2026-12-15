import HookMathlib.Restriction
import HookMathlib.RestrictionGeometry

/-!
# Half-size bounds for the diagonal case

Strict increase down a skew tableau's column bounds its length by the
number of letters. For a nonzero term of the self-pairing, both a shape
and its transpose occur as content. Their alphabet sizes sum to at most
`j+1`. For a balanced flow the analogous estimate counts the union of
one row and one column.
-/

noncomputable section
namespace HookLean.Young
open TauCeti YoungDiagram Finset

variable {r n m j : ℕ}

private theorem lrTableau_column {A D B : YoungDiagram} (T : LRTableau A D B) (k : ℕ) :
    D.colLen k - A.colLen k ≤ B.colLen 0 := by
  have hp (i : Fin (D.colLen k - A.colLen k)) :
      (A.colLen k + i.val, k) ∈ D := mem_iff_lt_colLen.mpr (by omega)
  have hn (i : Fin (D.colLen k - A.colLen k)) :
      (A.colLen k + i.val, k) ∉ A := mt mem_iff_lt_colLen.mp (by omega)
  let f : Fin (D.colLen k - A.colLen k) → Fin (B.colLen 0) := fun i =>
    ⟨T.val (A.colLen k + i.val) k, T.val.apply_lt_colLen_zero_of_content_le
      (fun k => (congrFun T.property.1 k).le) (not_lt.mp (mt mem_iff_lt_rowLen.mpr (hn i)))
        (mem_iff_lt_rowLen.mp (hp i))⟩
  have hf : StrictMono f := by
    intro i i' hii
    exact T.val.col_strict (Nat.add_lt_add_left hii _) (hn i) (hp i')
  simpa using Fintype.card_le_of_injective _ hf.injective

theorem lr_column {μ : n.Partition} {α : m.Partition} {β : j.Partition}
    (h : lr μ α β ≠ 0) (k : ℕ) :
    (ofPartition μ).colLen k - (ofPartition α).colLen k ≤ (ofPartition β).colLen 0 := by
  obtain ⟨T⟩ := (Nat.card_ne_zero.mp h).1
  exact lrTableau_column T k

theorem lr_row {μ : (m+j).Partition} {α : m.Partition} {β : j.Partition}
    (h : lr μ α β ≠ 0) (k : ℕ) :
    (ofPartition μ).rowLen k - (ofPartition α).rowLen k ≤ (ofPartition β).rowLen 0 := by
  have hc : lr μ.conjugate α.conjugate β.conjugate ≠ 0 := by rwa [lr_conjugate]
  have he := lr_column hc k
  rw [ofPartition_conjugate, ofPartition_conjugate, ofPartition_conjugate,
    colLen_transpose, colLen_transpose, colLen_transpose] at he
  exact he

/-- **Lemma 7.3**, the bound on every row and column of the removed diagram. -/
theorem skew_half {μ : n.Partition} {α : m.Partition} (hn : n = m+j)
    (h : stableHallInner ℂ j (skewSchur j μ α) (skewSchur j μ.conjugate α.conjugate) ≠ 0)
    (k : ℕ) :
    (ofPartition μ).rowLen k - (ofPartition α).rowLen k ≤ (j+1)/2 ∧
    (ofPartition μ).colLen k - (ofPartition α).colLen k ≤ (j+1)/2 := by
  subst n
  rw [stableHallInner_apply] at h
  obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero h
  rw [skewSchur_repr, skewSchur_repr] at hβ
  have hc := lr_conjugate μ α β.conjugate
  rw [Nat.Partition.conjugate_conjugate] at hc
  rw [hc] at hβ
  have h₁ : lr μ α β ≠ 0 := fun he => hβ (by rw [he, Nat.cast_zero, zero_mul])
  have h₂ : lr μ α β.conjugate ≠ 0 := fun he => hβ (by rw [he, Nat.cast_zero, mul_zero])
  have hr := lr_row h₁ k
  have hv := lr_column h₁ k
  have hr' := lr_row h₂ k
  have hv' := lr_column h₂ k
  rw [ofPartition_conjugate, rowLen_transpose] at hr'
  rw [ofPartition_conjugate, colLen_transpose] at hv'
  have hb := (ofPartition β).rowLen_zero_add_colLen_zero_le
  rw [card_ofPartition] at hb
  omega

theorem skew_within_self {μ : n.Partition} {α : m.Partition} (hn : n = m+j)
    (hμ : Separated r ((j+1)/2) μ) (hle : ofPartition α ≤ ofPartition μ)
    (h : stableHallInner ℂ j (skewSchur j μ α) (skewSchur j μ.conjugate α.conjugate) ≠ 0) :
    Within r (ofPartition μ) (ofPartition α) := by
  refine ⟨hμ.rank, hle, fun p => le_trans ?_ (hμ.gap p)⟩
  rcases p with ⟨_|_,i⟩
  · exact (skew_half hn h i).1
  · exact (skew_half hn h i).2

variable {M : Side r × Side r → ℕ} {δ : Side r → ℤ}

theorem IsFlow.total_cols (h : IsFlow j δ M) : ∑ p, colSum M p = j := by
  simpa only [colSum, rowSum, sum_comm (f := fun p q => M (p,q))] using h.total

theorem IsFlow.row_le (h : IsFlow j δ M) (p : Side r) : rowSum M p ≤ j := by
  rw [← h.total]
  exact single_le_sum (f := rowSum M) (fun _ _ => Nat.zero_le _) (mem_univ p)

theorem IsFlow.col_le (h : IsFlow j δ M) (p : Side r) : colSum M p ≤ j := by
  rw [← h.total_cols]
  exact single_le_sum (f := colSum M) (fun _ _ => Nat.zero_le _) (mem_univ p)

theorem IsFlow.union (h : IsFlow j δ M) (p : Side r) :
    rowSum M p + colSum M p ≤ j + M (p,p) := by
  have hr := add_sum_erase univ (rowSum M) (mem_univ p)
  rw [h.total] at hr
  have hc : M (p,p) + ∑ q ∈ univ.erase p, M (q,p) = colSum M p :=
    add_sum_erase univ (fun q => M (q,p)) (mem_univ p)
  have he : ∑ q ∈ univ.erase p, M (q,p) ≤ ∑ q ∈ univ.erase p, rowSum M q :=
    sum_le_sum fun q _ => single_le_sum (f := fun i => M (q,i))
      (fun _ _ => Nat.zero_le _) (mem_univ p)
  omega

/-- **Lemma 7.3**, the corresponding bound on every balanced-flow margin. -/
theorem IsFlow.half (h : IsFlow j 0 M) (p : Side r) :
    rowSum M p ≤ (j+1)/2 ∧ colSum M p ≤ (j+1)/2 := by
  have hd := h.div p
  rw [Pi.zero_apply] at hd
  have hu := h.union p
  have hc := h.cap p p rfl
  omega

end HookLean.Young
