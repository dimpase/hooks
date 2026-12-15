import HookMathlib.RestrictionGeometry
import TauCeti.Combinatorics.Young.OfRowLens

/-!
# Constructing a partition from its two lists of extensions

The Durfee square, its right part and its lower part give a bijective
description with nonnegative, weakly decreasing extension lengths.
Both lists are padded with zeros to the side of the square.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {r n a : ℕ}

structure Ends (r : ℕ) where
  len : Side r → ℕ
  anti (b : Bool) : Antitone fun i => len (b,i)

namespace Ends

variable (E : Ends r)

def outside (b : Bool) : YoungDiagram :=
  ofRowLensFin (fun i => E.len (b,i)) (E.anti b)

def data : DurfeeDiagramData :=
  ⟨r, ⟨(E.outside false).transpose, by rw [rowLen_transpose]; exact colLen_zero_ofRowLensFin_le ..⟩,
      ⟨(E.outside true).transpose, by rw [rowLen_transpose]; exact colLen_zero_ofRowLensFin_le ..⟩⟩

def diagram : YoungDiagram := durfeeDissection.symm E.data

theorem rank_diagram : E.diagram.durfeeSize = r := durfeeSize_durfeeDissection_symm _

theorem row (i : Fin r) : E.diagram.rowLen i = r + E.len (false,i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, diagram, mem_durfeeDissection_symm]
  simp only [data, mem_transpose, Prod.swap_prod_mk, outside]
  simp only [mem_iff_lt_rowLen,
    rowLen_ofRowLensFin _ _ i]
  omega

theorem col (i : Fin r) : E.diagram.colLen i = r + E.len (true,i) := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_colLen, diagram, mem_durfeeDissection_symm]
  simp only [data, mem_transpose, Prod.swap_prod_mk, outside]
  simp only [mem_iff_lt_rowLen,
    rowLen_ofRowLensFin _ _ i]
  omega

theorem line_eq (p : Side r) : line E.diagram p = r + E.len p := by
  obtain ⟨b,i⟩ := p
  cases b
  · exact E.row i
  · exact E.col i

@[simp] theorem extension_eq (p : Side r) : extension E.diagram p = E.len p := by
  rw [extension, line_eq, Nat.add_sub_cancel_left]

def size := r^2 + (∑ i, E.len (false,i)) + ∑ i, E.len (true,i)

theorem card : E.diagram.card = E.size := by
  change E.diagram.cells.card = _
  rw [card_cells_eq_durfeeDissection, diagram, Equiv.apply_symm_apply]
  change r^2 + (E.outside false).transpose.card + (E.outside true).transpose.card = _
  rw [card_transpose, card_transpose, outside, outside, card_ofRowLensFin, card_ofRowLensFin]
  rfl

def shape (h : E.size = n) : Nat.Partition n := E.diagram.toPartition (E.card.trans h)

@[simp] theorem of_shape (h : E.size = n) : ofPartition (E.shape h) = E.diagram :=
  ofPartition_toPartition ..

@[simp] theorem rank_shape (h : E.size = n) : rank (E.shape h) = r := by
  rw [rank, of_shape, rank_diagram]

end Ends

/-- The next extension on either side, with zero beyond the square. -/
def nextEnd (f : Side r → ℕ) (p : Side r) :=
  if h : p.2.val + 1 < r then f (p.1,⟨p.2.val+1,h⟩) else 0

theorem row_after {D : YoungDiagram} {i : ℕ} (h : D.durfeeSize ≤ i) : D.rowLen i ≤ i :=
  le_of_not_gt fun h' => (not_lt_of_ge h) ((mk_mem_iff_lt_durfeeSize _ _).mp
    (mem_iff_lt_rowLen.mpr h'))

theorem col_after {D : YoungDiagram} {i : ℕ} (h : D.durfeeSize ≤ i) : D.colLen i ≤ i := by
  rw [← rowLen_transpose]
  exact row_after (by rwa [durfeeSize_transpose])

theorem gap_eq {D : YoungDiagram} (hD : D.durfeeSize = r) (p : Side r) :
    gap D p = extension D p - nextEnd (extension D) p := by
  rw [gap, nextEnd]
  by_cases h : p.2.val + 1 < r
  · rw [dite_eq_left h]
    rfl
  · rw [dite_eq_right h]
    have he : p.2.val+1 = r := by omega
    rw [he]
    have hr := row_after hD.le
    have hc := col_after hD.le
    split <;> omega

theorem Ends.separated (E : Ends r) (h : E.size = n)
    (hg : ∀ p, a + nextEnd E.len p ≤ E.len p) : Separated r a (E.shape h) := by
  refine ⟨E.rank_shape h, fun p => ?_⟩
  have eq : (extension E.diagram : Side r → ℕ) = E.len := funext E.extension_eq
  rw [Ends.of_shape, gap_eq E.rank_diagram, eq]
  exact Nat.le_sub_of_add_le (hg p)

/-- Recover the extensions of a given partition. -/
def ends (r : ℕ) (D : YoungDiagram) : Ends r where
  len := extension D
  anti b := by
    intro i j hij
    cases b
    · exact Nat.sub_le_sub_right (D.rowLen_anti _ _ hij) _
    · exact Nat.sub_le_sub_right (D.colLen_anti _ _ hij) _

theorem ends_diagram {D : YoungDiagram} (hD : D.durfeeSize = r) :
    (ends r D).diagram = D := by
  refine eq_of_line_eq (Ends.rank_diagram _) hD fun p => ?_
  rw [Ends.line_eq]
  exact Nat.add_sub_of_le (rank_le_line hD p)

theorem ends_size (μ : Nat.Partition n) (h : rank μ = r) : (ends r (ofPartition μ)).size = n := by
  rw [← Ends.card, ends_diagram h, card_ofPartition]

theorem delta_zero_iff (μ ν : Nat.Partition n) (hμ : rank μ = r) (hν : rank ν = r) :
    delta r μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h => ?_, by rintro rfl; exact delta_self ..⟩
  apply ofPartition_injective
  refine eq_of_line_eq hμ hν fun p => ?_
  have he := congrFun h p
  have h₁ := rank_le_line hμ p
  have h₂ := rank_le_line hν p
  simp only [delta, extension, Pi.zero_apply] at he
  omega

end HookLean.Young
