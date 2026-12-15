import HookMathlib.RestrictionDefs

/-!
# Removals from the two extensions

For an inner diagram `A ≤ D`, the differences of the first `r` row and
column lengths record all removals once the square survives. Each gap is
the distance to the next extension or to the edge of the square. Removing
at most the gap from every segment suffices to retain the square.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

variable {r m n : ℕ} {A B D : YoungDiagram}

def removed (D A : YoungDiagram) (p : Side r) : ℕ := line D p - line A p

theorem line_mono (h : A ≤ D) (p : Side r) : line A p ≤ line D p := by
  unfold line
  split
  · exact colLen_le_of_le h _
  · exact rowLen_le_of_le h _

theorem rank_le_line (h : D.durfeeSize = r) (p : Side r) : r ≤ line D p := by
  rcases p with ⟨b,i⟩
  cases r with
  | zero => exact Nat.zero_le _
  | succ r =>
    have hi : i.val < D.durfeeSize := h.symm ▸ i.isLt
    have hr : r < D.durfeeSize := by omega
    cases b
    · exact mem_iff_lt_rowLen.mp (mk_mem_of_lt_durfeeSize hi hr)
    · exact mem_iff_lt_colLen.mp (mk_mem_of_lt_durfeeSize hr hi)

theorem gap_le_extension (D : YoungDiagram) (p : Side r) : gap D p ≤ extension D p :=
  Nat.sub_le _ _

theorem le_of_line_le (hA : A.durfeeSize = r) (h : ∀ p : Side r, line A p ≤ line B p) :
    A ≤ B := by
  rintro ⟨i,k⟩ hik
  by_cases hi : i < r
  · exact mem_iff_lt_rowLen.mpr ((mem_iff_lt_rowLen.mp hik).trans_le (h (false,⟨i,hi⟩)))
  · have hk : k < r := by
      by_contra! hk
      exact mk_notMem_of_durfeeSize_le (by omega : A.durfeeSize ≤ i) (by omega) hik
    exact mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hik).trans_le (h (true,⟨k,hk⟩)))

theorem eq_of_line_eq (hA : A.durfeeSize = r) (hB : B.durfeeSize = r)
    (h : ∀ p : Side r, line A p = line B p) : A = B :=
  le_antisymm (le_of_line_le hA (fun p => (h p).le)) (le_of_line_le hB (fun p => (h p).ge))

private theorem row_removed_le (h : A ≤ D) (i : ℕ) :
    D.rowLen i - A.rowLen i ≤ D.card - A.card := by
  have hsub : A.row i ⊆ D.row i := by
    intro c hc
    exact mem_row_iff.mpr ⟨h (mem_row_iff.mp hc).1, (mem_row_iff.mp hc).2⟩
  rw [rowLen_eq_card, rowLen_eq_card, ← card_sdiff_of_subset hsub, YoungDiagram.card,
    YoungDiagram.card, ← card_sdiff_of_subset (cells_subset_iff.mpr h)]
  apply card_le_card
  intro c hc
  obtain ⟨hc,hc'⟩ := mem_sdiff.mp hc
  obtain ⟨hD,hi⟩ := mem_row_iff.mp hc
  exact mem_sdiff.mpr ⟨hD, fun hA => hc' (mem_row_iff.mpr ⟨hA,hi⟩)⟩

theorem removed_le_card (h : A ≤ D) (p : Side r) : removed D A p ≤ D.card - A.card := by
  rcases p with ⟨_|_, i⟩
  · exact row_removed_le h i
  · simpa only [card_transpose, rowLen_transpose, removed, line, ↓reduceIte] using
      row_removed_le (transpose_le_iff.mpr h) i

/-- The total length of the removed segments is the size of the skew shape. -/
theorem card_add_removed (hD : D.durfeeSize = r) (hA : A.durfeeSize = r) (h : A ≤ D) :
    A.card + ∑ p : Side r, removed D A p = D.card := by
  rw [card_eq_sum_hookLength_diag, card_eq_sum_hookLength_diag, hD, hA,
    ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, Fintype.sum_prod_type,
    Fintype.sum_bool, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hr : r ≤ A.rowLen i := rank_le_line hA (false,i)
  have hc : r ≤ A.colLen i := rank_le_line hA (true,i)
  have hr' := rowLen_le_of_le h i
  have hc' := colLen_le_of_le h i
  simp only [hookLength_def, armLength_def, legLength_def, removed, line, Bool.false_eq_true,
    ↓reduceIte]
  omega

theorem removed_add (hab : A ≤ B) (hbd : B ≤ D) (p : Side r) :
    removed D B p + removed B A p = removed D A p := by
  have h₁ := line_mono hab p
  have h₂ := line_mono hbd p
  unfold removed
  omega

/-- The skew diagram consists of disjoint terminal segments on either side of the square. -/
structure Within (r : ℕ) (D A : YoungDiagram) : Prop where
  rank : D.durfeeSize = r
  le : A ≤ D
  small : ∀ p : Side r, removed D A p ≤ gap D p

theorem Within.inner_line (h : Within r D A) (p : Side r) : r ≤ line A p := by
  have hs := (h.small p).trans (gap_le_extension D p)
  have hr := rank_le_line h.rank p
  unfold removed extension at hs
  omega

theorem Within.inner_rank (h : Within r D A) : A.durfeeSize = r := by
  apply eq_of_forall_lt_iff
  intro i
  rw [← mk_mem_iff_lt_durfeeSize]
  constructor
  · exact fun hi => h.rank ▸ (D.mk_mem_iff_lt_durfeeSize _).mp (h.le hi)
  · intro hi
    exact mem_iff_lt_rowLen.mpr (hi.trans_le (h.inner_line (false,⟨i,hi⟩)))

theorem Within.middle (h : Within r D A) (h₁ : A ≤ B) (h₂ : B ≤ D) : Within r D B :=
  ⟨h.rank, h₂, fun p => (Nat.sub_le_sub_left (line_mono h₁ p) _).trans (h.small p)⟩

theorem Within.total (h : Within r D A) : A.card + ∑ p : Side r, removed D A p = D.card :=
  card_add_removed h.rank h.inner_rank h.le

theorem Within.sum {μ : n.Partition} {α : m.Partition}
    (h : Within r (ofPartition μ) (ofPartition α)) :
    ∑ p : Side r, removed (ofPartition μ) (ofPartition α) p = n-m := by
  have he := h.total
  rw [card_ofPartition, card_ofPartition] at he
  omega

theorem Within.transpose (h : Within r D A) : Within r D.transpose A.transpose := by
  refine ⟨by rw [durfeeSize_transpose, h.rank], transpose_le_iff.mpr h.le, ?_⟩
  rintro ⟨b,i⟩
  have hp := h.small (!b,i)
  cases b <;> simpa [gap, extension, removed, line] using hp

theorem Separated.within {μ : n.Partition} {α : m.Partition} {a : ℕ}
    (h : Separated r a μ) (ha : n-m ≤ a) (hle : ofPartition α ≤ ofPartition μ) :
    Within r (ofPartition μ) (ofPartition α) := by
  refine ⟨h.rank, hle, fun p => ?_⟩
  have hp := removed_le_card hle p
  rw [card_ofPartition, card_ofPartition] at hp
  exact hp.trans (ha.trans (h.gap p))

end HookLean.Young
