import HookMathlib.DoubleLossGeometry
import TauCeti.Combinatorics.Young.Rect.Basic

/-!
# Opening one extra space at the end of the first row

Extend the first rows of both diagrams by one cell. The removal lengths
are unchanged. Only the first row gap increases, so a single overlap
there becomes a separated removal.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram

variable {D D' A A' : YoungDiagram} {m n : ℕ}

private def grow (D : YoungDiagram) := D ⊔ rect 1 (D.rowLen 0+1)

private theorem grow_cells (D : YoungDiagram) :
    (grow D).cells = insert (0,D.rowLen 0) D.cells := by
  ext ⟨i,k⟩
  rw [Finset.mem_insert, mem_cells, mem_cells, grow, mem_sup, mem_rect]
  cases i
  · simp [mem_iff_lt_rowLen]
    omega
  · simp

private theorem grow_card (D : YoungDiagram) : (grow D).card = D.card + 1 := by
  rw [YoungDiagram.card, grow_cells, Finset.card_insert_of_notMem (by simp [mem_iff_lt_rowLen])]

private theorem grow_shifted (D : YoungDiagram) : Shifted D (grow D) := by
  constructor
  · refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_iff_lt_rowLen, grow, mem_sup, mem_rect, mem_iff_lt_rowLen]
    dsimp
    omega
  · intro k
    refine eq_of_forall_lt_iff fun i => ?_
    rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, grow, mem_sup, mem_rect]
    simp

def slide (μ : n.Partition) : (n+1).Partition :=
  (grow (ofPartition μ)).toPartition (by rw [grow_card,card_ofPartition])

theorem slide_shifted (μ : n.Partition) : Shifted (ofPartition μ) (ofPartition (slide μ)) := by
  rw [slide, ofPartition_toPartition]
  exact grow_shifted _

theorem Shifted.rank (h : Shifted D D') (hr : D.durfeeSize = 2) : D'.durfeeSize = 2 := by
  have h₁ : 1 < D'.durfeeSize := by
    rw [← mk_mem_iff_lt_durfeeSize, mem_iff_lt_rowLen, h.2 0,
      ← mem_iff_lt_rowLen, mk_mem_iff_lt_durfeeSize, hr]
    decide
  have h₂ : ¬2 < D'.durfeeSize := by
    rw [← mk_mem_iff_lt_durfeeSize, mem_iff_lt_rowLen, h.2 1,
      ← mem_iff_lt_rowLen, mk_mem_iff_lt_durfeeSize, hr]
    decide
  omega

theorem Shifted.col (h : Shifted D D') (hr : D.durfeeSize = 2) (i : Fin 2) :
    D'.colLen i = D.colLen i := by
  refine eq_of_forall_lt_iff fun k => ?_
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen]
  cases k
  · have : 2 ≤ D.rowLen 0 := rank_le_line hr (false,0)
    rw [h.1]
    omega
  · rw [h.2]

theorem Shifted.line (h : Shifted D D') (hr : D.durfeeSize = 2) (p : Side 2) :
    Young.line D' p = Young.line D p + if p = (false,0) then 1 else 0 := by
  rcases p with ⟨_|_,i⟩
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact h.1
    · exact h.2 0
  · exact h.col hr i

theorem Shifted.gap (h : Shifted D D') (hr : D.durfeeSize = 2) (p : Side 2) :
    Young.gap D' p = Young.gap D p + if p = (false,0) then 1 else 0 := by
  rcases p with ⟨b,i⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [first_gap (h.rank hr), first_gap hr, h.line hr, h.line hr (b,1)]
    have ha := line_anti D b
    simp only [Prod.mk.injEq, show (1 : Fin 2) ≠ 0 by decide, and_false, ↓reduceIte, add_zero]
    split <;> omega
  · rw [second_gap (h.rank hr), second_gap hr, h.line hr]
    simp

theorem Intact.slide_removed (h : Intact m D A) (hD : Shifted D D') (hA : Shifted A A') :
    (removed D' A' : Side 2 → ℕ) = removed D A := by
  funext p
  rw [removed, removed, hD.line h.outer, hA.line h.inner]
  omega

theorem Intact.slide_within (h : Intact m D A) (hD : Shifted D D') (hA : Shifted A A')
    (hg : m ≤ gap D (false,(0 : Fin 2)))
    (hs : ∀ p : Side 2, p ≠ (false,0) → removed D A p ≤ gap D p) :
    Within 2 D' A' := by
  refine ⟨hD.rank h.outer, ?_, fun p => ?_⟩
  · refine le_of_line_le (hA.rank h.inner) fun p => ?_
    rw [hD.line h.outer, hA.line h.inner]
    exact Nat.add_le_add_right (line_mono h.le _) _
  · rw [h.slide_removed hD hA, hD.gap h.outer]
    split
    · rename_i hp
      subst p
      exact (h.small _).trans (Nat.add_le_add_right hg _)
    · rename_i hp
      simpa only [add_zero] using hs p hp

end HookLean.Young.Loss
