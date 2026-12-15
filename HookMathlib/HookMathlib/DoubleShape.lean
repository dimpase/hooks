import HookMathlib.Ends
import HookLean.Extremal

/-!
# The four gaps as coordinates on double hooks

For rows A, B, then C twos and D ones, the gaps in row order
followed by column order are A-B, B-2, D and C. Unlike A and B
these coordinates are independent nonnegative integers.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {n s : ℕ}

def gapList (μ : n.Partition) : Side 2 → ℕ := gap (ofPartition μ)

def doubleEnds (g : Side 2 → ℕ) : Ends 2 where
  len p := (if p.2 = 0 then g (p.1,0) else 0) + g (p.1,1)
  anti b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem doubleEnds_size (g : Side 2 → ℕ) :
    (doubleEnds g).size = 4 + g (false,0) + 2*g (false,1) + 2*g (true,1) + g (true,0) := by
  simp [Ends.size, Fin.sum_univ_two, doubleEnds]
  omega

theorem doubleEnds_gap (g : Side 2 → ℕ) (p : Side 2) :
    gap (doubleEnds g).diagram p = g p := by
  rw [gap_eq (Ends.rank_diagram _), show (extension (doubleEnds g).diagram : Side 2 → ℕ) =
    (doubleEnds g).len from funext (Ends.extension_eq _)]
  obtain ⟨b,i⟩ := p
  fin_cases i <;> simp [nextEnd,doubleEnds]

theorem doubleEnds_inverse {μ : n.Partition} (hr : rank μ = 2) :
    (doubleEnds (gapList μ)).diagram = ofPartition μ := by
  let D := ofPartition μ
  have e (b : Bool) : extension D (b,(0 : Fin 2)) ≥ extension D (b,(1 : Fin 2)) :=
    (ends 2 D).anti b (by decide : (0 : Fin 2) ≤ 1)
  refine eq_of_line_eq (Ends.rank_diagram _) hr ?_
  rintro ⟨b,i⟩
  rw [Ends.line_eq]
  suffices he : (doubleEnds (gapList μ)).len (b,i) = extension D (b,i) by
    rw [he]
    exact Nat.add_sub_of_le (rank_le_line hr _)
  change (doubleEnds (gap D)).len (b,i) = _
  have hD : D.durfeeSize = 2 := hr
  fin_cases i <;> simp [doubleEnds,gap_eq hD,nextEnd,Nat.sub_add_cancel (e b)]

theorem double_size {μ : n.Partition} (hr : rank μ = 2) :
    n = 4 + gapList μ (false,0) + 2*gapList μ (false,1) +
        2*gapList μ (true,1) + gapList μ (true,0) := by
  rw [← doubleEnds_size, ← Ends.card, doubleEnds_inverse hr, card_ofPartition]

theorem size_of_separated {μ : n.Partition} (h : Separated 2 s μ) : 6*s+4 ≤ n := by
  have hg (p) : s ≤ gapList μ p := h.gap p
  have := hg (false,0)
  have := hg (false,1)
  have := hg (true,0)
  have := hg (true,1)
  have := double_size h.rank
  omega

theorem doubleEnds_rows (g : Side 2 → ℕ) :
    (doubleEnds g).diagram.rowLens =
      Extremal.double (g (false,0)+g (false,1)+2) (g (false,1)+2) (g (true,1)) (g (true,0)) := by
  let D := (doubleEnds g).diagram
  have hc : D.colLen 0 = 2 + (g (true,0)+g (true,1)) := Ends.col (doubleEnds g) 0
  have hc' : D.colLen 1 = 2 + g (true,1) := by
    simpa [D, doubleEnds] using Ends.col (doubleEnds g) 1
  apply List.ext_getElem
  · rw [length_rowLens, hc]
    simp only [Extremal.double, List.length_cons, List.length_append, List.length_replicate]
    omega
  intro i hi hj
  rw [get_rowLens]
  rw [length_rowLens, hc] at hi
  obtain _|_|k := i
  · simpa [Extremal.double, doubleEnds, add_comm 2] using Ends.row (doubleEnds g) 0
  · simpa [Extremal.double, doubleEnds, add_comm 2] using Ends.row (doubleEnds g) 1
  simp only [Extremal.double, List.getElem_cons_succ]
  have hur : D.rowLen (k+2) ≤ 2 :=
    (D.rowLen_anti 2 _ (by omega)).trans (row_after (Ends.rank_diagram _).le)
  have hlo : 0 < D.rowLen (k+2) :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (by omega))
  have he : 1 < D.rowLen (k+2) ↔ k+2 < D.colLen 1 := by
    rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen]
  by_cases hk : k < g (true,1)
  · rw [List.getElem_append_left (by simp [hk]), List.getElem_replicate]
    change D.rowLen (k+2) = 2
    omega
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
    change D.rowLen (k+2) = 1
    omega

end HookLean.Young
