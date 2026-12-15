import HookMathlib.RestrictionStrip
import TauCeti.Combinatorics.Young.Corner

/-!
# Simultaneous horizontal and vertical strips

An inner diagram is obtained by a simultaneous horizontal and vertical
strip removal exactly when the removed cells form a subset of the
outer corners. Every such subset can be removed simultaneously.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

variable {D A : YoungDiagram} {m j : ℕ}

theorem strips_iff_corners (h : A ≤ D) :
    D.InterlacedBy A ∧ D.IsVerticalStrip A ↔ D.cells \ A.cells ⊆ D.corners := by
  constructor
  · rintro ⟨hi,hv⟩ ⟨i,k⟩ hc
    obtain ⟨hd,ha⟩ := mem_sdiff.mp hc
    have ha' : A.rowLen i ≤ k := le_of_not_gt (fun he => ha (mem_iff_lt_rowLen.mpr he))
    exact mem_corners.mpr ⟨hd,
      fun he => (Nat.not_lt.mpr ((hv.rowLen_le_succ i).trans (Nat.succ_le_succ ha')))
        (mem_iff_lt_rowLen.mp he),
      fun he => (Nat.not_lt.mpr ((hi.rowLen_succ_le i).trans ha')) (mem_iff_lt_rowLen.mp he)⟩
  · intro hs
    have hc (i : ℕ) (h' : A.rowLen i < D.rowLen i) : D.IsCorner (i,A.rowLen i) :=
      mem_corners.mp (hs (mem_sdiff.mpr ⟨mem_iff_lt_rowLen.mpr h',
        fun he => lt_irrefl _ (mem_iff_lt_rowLen.mp he)⟩))
    constructor
    · refine interlacedBy_iff.mpr fun i => ⟨?_, rowLen_le_of_le h _⟩
      by_contra! he
      exact (hc i (he.trans_le (D.rowLen_anti i (i+1) (by omega)))).below_notMem
        (mem_iff_lt_rowLen.mpr he)
    · refine isVerticalStrip_iff.mpr fun i => ⟨rowLen_le_of_le h _, ?_⟩
      by_contra! he
      exact (hc i (by omega)).right_notMem (mem_iff_lt_rowLen.mpr he)

def removeCorners (D : YoungDiagram) (S : Finset (ℕ × ℕ)) (h : S ⊆ D.corners) :
    YoungDiagram where
  cells := D.cells \ S
  isLowerSet := by
    intro a b hba ha
    obtain ⟨hd,hs⟩ := mem_sdiff.mp ha
    exact mem_sdiff.mpr ⟨D.isLowerSet hba hd,
      fun hb => hs (((mem_corners.mp (h hb)).eq_of_le hd hba).symm ▸ hb)⟩

open scoped Classical in
theorem count_corner_subsets (μ : (m+j).Partition) :
    (Finset.univ.filter fun α : m.Partition =>
      (ofPartition μ).InterlacedBy (ofPartition α) ∧
      (ofPartition μ).IsVerticalStrip (ofPartition α)).card =
        (ofPartition μ).corners.card.choose j := by
  let F := ofPartition μ
  have hf : F.cells.card = m+j := card_ofPartition μ
  rw [← card_powersetCard]
  refine card_bij (fun α _ => F.cells \ (ofPartition α).cells) ?_ ?_ ?_
  · intro α hα
    have h := (mem_filter.mp hα).2
    refine mem_powersetCard.mpr ⟨(strips_iff_corners h.1.le).mp h,?_⟩
    rw [card_sdiff_of_subset (cells_subset_iff.mpr h.1.le), hf,
      show (ofPartition α).cells.card = m from card_ofPartition α, Nat.add_sub_cancel_left]
  · intro α hα β hβ he
    have ha : (ofPartition α).cells ⊆ F.cells := cells_subset_iff.mpr (mem_filter.mp hα).2.1.le
    have hb : (ofPartition β).cells ⊆ F.cells := cells_subset_iff.mpr (mem_filter.mp hβ).2.1.le
    apply ofPartition_injective
    apply YoungDiagram.ext
    exact (Finset.sdiff_sdiff_eq_self ha).symm.trans
      ((congrArg (F.cells \ ·) he).trans (Finset.sdiff_sdiff_eq_self hb))
  · intro S hs
    obtain ⟨hc,hj⟩ := mem_powersetCard.mp hs
    have hl : S ⊆ F.cells := hc.trans (corners_subset_cells _)
    let B := removeCorners F S hc
    have hb : B.card = m := by
      change (F.cells \ S).card = m
      rw [card_sdiff_of_subset hl, hf, hj, Nat.add_sub_cancel]
    have hle : B ≤ F := cells_subset_iff.mp sdiff_subset
    have hd : F.cells \ B.cells = S := Finset.sdiff_sdiff_eq_self hl
    refine ⟨B.toPartition hb,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [ofPartition_toPartition]
      exact (strips_iff_corners hle).mpr (hd ▸ hc)
    · rw [ofPartition_toPartition, hd]

end HookLean.Young
