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

theorem translated_middle (hn : D.card = A.card + (2*m+1))
    (hr : D.rowLen 1 = m+2) (hc : D.colLen 1 = m+2) (ha : A ≤ D) (hcell : (1,1) ∉ A) :
    Translated A D (hookDiagram m m) := by
  refine ⟨ha, (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro x hx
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
  · rw [card_image_of_injective _ offset_injective, card_sdiff_of_subset (cells_subset_iff.mpr ha)]
    change D.card - A.card ≤ (hookDiagram m m).card
    rw [card_hookDiagram]
    omega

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
