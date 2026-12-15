import HookMathlib.LossTranslation
import HookMathlib.Restriction

/-!
# The one removal meeting the Durfee square

Deleting the second diagonal cell forces the rest of its row and
column to be deleted too. Those cells already have the full prescribed
size. The translated shape is the self-conjugate hook with arm and leg
of length `m`, so the skew pairing contributes exactly one.
-/

noncomputable section
namespace HookLean.Young.Loss

open TauCeti YoungDiagram Finset
open scoped Classical
variable {n k m : ℕ} {D A : YoungDiagram}

private theorem middle_subset (hr : D.rowLen 1 = m+2) (hc : D.colLen 1 = m+2)
    (hcell : (1,1) ∉ A) : (hookDiagram m m).cells.image offset ⊆ D.cells \ A.cells := by
  intro x hx
  obtain ⟨⟨i,j⟩,h,rfl⟩ := mem_image.mp hx
  rw [mem_cells, mem_hookDiagram] at h
  simp only [offset, mem_sdiff, mem_cells]
  constructor
  · rcases h with ⟨hi,hj⟩ | ⟨hj,hi⟩
    · change i = 0 at hi
      change j ≤ m at hj
      subst i
      exact mem_iff_lt_rowLen.mpr (by change j+1 < D.rowLen 1; omega)
    · change j = 0 at hj
      change i ≤ m at hi
      subst j
      exact mem_iff_lt_colLen.mpr (by change i+1 < D.colLen 1; omega)
  · exact fun h => hcell (A.up_left_mem (Nat.succ_pos _) (Nat.succ_pos _) h)

theorem translated_middle (hn : D.card = A.card + (2*m+1))
    (hr : D.rowLen 1 = m+2) (hc : D.colLen 1 = m+2) (ha : A ≤ D) (hcell : (1,1) ∉ A) :
    Translated A D (hookDiagram m m) := by
  refine ⟨ha, (eq_of_subset_of_card_le (middle_subset hr hc hcell) ?_).symm⟩
  rw [card_image_of_injective _ offset_injective, card_sdiff_of_subset (cells_subset_iff.mpr ha)]
  change D.card - A.card ≤ (hookDiagram m m).card
  rw [card_hookDiagram]
  omega

/-- The maximal subdiagram avoiding the second diagonal cell. -/
private def border (D : YoungDiagram) : YoungDiagram where
  cells := D.cells.filter fun p => p.1 = 0 ∨ p.2 = 0
  isLowerSet := by
    intro p q hpq hq
    obtain ⟨hq,h⟩ := mem_filter.mp hq
    refine mem_filter.mpr ⟨D.isLowerSet hpq hq, ?_⟩
    exact h.imp (fun h => Nat.eq_zero_of_le_zero (hpq.1.trans h.le))
      (fun h => Nat.eq_zero_of_le_zero (hpq.2.trans h.le))

private theorem border_le (D : YoungDiagram) : border D ≤ D :=
  fun _ hx => (mem_filter.mp hx).1

private theorem border_not (D : YoungDiagram) : (1,1) ∉ border D := by
  intro h
  have hx : (1 : ℕ) = 0 ∨ (1 : ℕ) = 0 := (mem_filter.mp h).2
  omega

private theorem le_border (ha : A ≤ D) (hcell : (1,1) ∉ A) : A ≤ border D := by
  rintro ⟨i,j⟩ hij
  refine mem_filter.mpr ⟨ha hij, ?_⟩
  change i = 0 ∨ j = 0
  by_contra! h
  exact hcell (A.up_left_mem (by omega) (by omega) hij)

private theorem border_card (hd : D.durfeeSize = 2) (hr : D.rowLen 1 = m+2)
    (hc : D.colLen 1 = m+2) : (border D).card = D.card - (2*m+1) := by
  have he : D.cells \ (border D).cells = (hookDiagram m m).cells.image offset := by
    apply Subset.antisymm _ (middle_subset hr hc (border_not D))
    rintro ⟨i,j⟩ h
    obtain ⟨hD,hb⟩ := mem_sdiff.mp h
    have hpos : ¬(i = 0 ∨ j = 0) := fun he => hb (mem_filter.mpr ⟨hD,he⟩)
    refine mem_image.mpr ⟨(i-1,j-1),?_,Prod.ext (Nat.sub_add_cancel (by omega))
      (Nat.sub_add_cancel (by omega))⟩
    rw [mem_cells, mem_hookDiagram]
    have hnear : i = 1 ∨ j = 1 := by
      by_contra! hn
      exact mk_notMem_of_durfeeSize_le (μ := D) (i := i) (j := j) (by omega) (by omega) hD
    rcases hnear with rfl | rfl
    · have := mem_iff_lt_rowLen.mp ((mem_cells _).mp hD)
      exact Or.inl ⟨rfl,by dsimp; omega⟩
    · have := mem_iff_lt_colLen.mp ((mem_cells _).mp hD)
      exact Or.inr ⟨rfl,by dsimp; omega⟩
  have hh := card_sdiff_add_card_eq_card (cells_subset_iff.mpr (border_le D))
  rw [he, card_image_of_injective _ offset_injective] at hh
  change (hookDiagram m m).card + (border D).card = D.card at hh
  rw [card_hookDiagram] at hh
  omega

theorem missing_unique {μ : n.Partition} (hd : rank μ = 2)
    (hr : (ofPartition μ).rowLen 1 = m+2) (hc : (ofPartition μ).colLen 1 = m+2) :
    ∃! α : (n-(2*m+1)).Partition, ofPartition α ≤ ofPartition μ ∧ (1,1) ∉ ofPartition α := by
  have hcard := border_card hd hr hc
  rw [card_ofPartition] at hcard
  refine ⟨(border (ofPartition μ)).toPartition hcard, ?_, ?_⟩
  · dsimp only
    rw [ofPartition_toPartition]
    exact ⟨border_le _, border_not _⟩
  · rintro α ⟨ha,hcell⟩
    apply ofPartition_injective
    rw [ofPartition_toPartition]
    refine YoungDiagram.ext (eq_of_subset_of_card_le (cells_subset_iff.mpr (le_border ha hcell)) ?_)
    change (border (ofPartition μ)).card ≤ (ofPartition α).card
    rw [hcard, card_ofPartition]

private theorem lr_middle {μ : n.Partition} {α : k.Partition}
    (ht : Translated (ofPartition α) (ofPartition μ) (hookDiagram m m))
    (β : (2*m+1).Partition) :
    lr μ α β = if hookDiagram m m = ofPartition β then 1 else 0 := by
  rw [lr, Nat.card_congr (ht.lrEquiv _), natCard_lrTableau_bot_left]

theorem middle_skew_pair {μ : n.Partition} {α : k.Partition}
    (hn : n = k + (2*m+1)) (hr : (ofPartition μ).rowLen 1 = m+2)
    (hc : (ofPartition μ).colLen 1 = m+2) (ha : ofPartition α ≤ ofPartition μ)
    (hcell : (1,1) ∉ ofPartition α) :
    stableHallInner ℂ (2*m+1) (skewSchur (2*m+1) μ α)
      (skewSchur (2*m+1) μ.conjugate α.conjugate) = 1 := by
  have he : (ofPartition μ).card = (ofPartition α).card + (2*m+1) := by
    rwa [card_ofPartition, card_ofPartition]
  have hs := translated_middle he hr hc ha hcell
  have ht : Translated (ofPartition α.conjugate) (ofPartition μ.conjugate) (hookDiagram m m) := by
    apply translated_middle
    · rwa [card_ofPartition, card_ofPartition]
    · rwa [ofPartition_conjugate, rowLen_transpose]
    · rwa [ofPartition_conjugate, colLen_transpose]
    · rw [ofPartition_conjugate,ofPartition_conjugate]
      exact YoungDiagram.transpose_mono ha
    · rwa [ofPartition_conjugate, mem_transpose]
  have hcard : (hookDiagram m m).card = 2*m+1 := by rw [card_hookDiagram]; omega
  let β := (hookDiagram m m).toPartition hcard
  have hβ : hookDiagram m m = ofPartition β := (ofPartition_toPartition hcard).symm
  rw [stableHallInner_apply, Fintype.sum_eq_single β]
  · simp only [skewSchur_repr, lr_middle hs, lr_middle ht, ite_eq_left hβ,
      Nat.cast_one, mul_one]
  · intro γ hγ
    have hne : hookDiagram m m ≠ ofPartition γ :=
      fun h => hγ (ofPartition_injective (h.symm.trans hβ))
    rw [skewSchur_repr, lr_middle hs, ite_eq_right hne, Nat.cast_zero, zero_mul]

end HookLean.Young.Loss
