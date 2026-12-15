import HookMathlib.AppendixDelete
import HookMathlib.AppendixFrame
import HookMathlib.RestrictionBlocks

/-!
# Prescribing a Littlewood–Richardson coefficient by padding

Since first column heights add, we transpose and delete a row. The
remaining first row lengths add too, so a second application of the
row-deletion bijection recovers the original coefficient. This works for
arbitrary positive padding sizes whose sum pads the outer shape.
-/

noncomputable section
namespace HookLean.Appendix
open TauCeti YoungDiagram Young

private theorem transpose_lr (I O C : YoungDiagram) (h : O.card = I.card + C.card) :
    Nat.card (LRTableau I.transpose O.transpose C.transpose) =
      Nat.card (LRTableau I O C) := by
  simpa only [lr, Nat.Partition.conjugate, ofPartition_toPartition] using
    lr_conjugate (O.toPartition h) (I.toPartition rfl) (C.toPartition rfl)

theorem lr_frame (I O C : YoungDiagram) (h : O.card = I.card + C.card)
    (S T : ℕ) (hi : I.card < S) (hc : C.card < T) (ho : O.card < S+T) :
    Nat.card (LRTableau (frame I S hi) (frame O (S+T) ho) (frame C T hc)) =
      Nat.card (LRTableau I O C) := by
  rw [← transpose_lr _ _ _ (by rw [card_frame, card_frame, card_frame]; omega)]
  have top : (frame O (S+T) ho).transpose.rowLen 0 =
      (frame I S hi).transpose.rowLen 0 + (frame C T hc).transpose.rowLen 0 := by
    simp only [rowLen_transpose, height_frame]
  rw [lr_dropRows top (by rw [colLen_transpose, top_frame]; omega),
    drop_frame, drop_frame, drop_frame,
    transpose_lr _ _ _ (by rw [card_withTop, card_withTop, card_withTop]; omega)]
  have second : (withTop O (S+T) ho).rowLen 0 =
      (withTop I S hi).rowLen 0 + (withTop C T hc).rowLen 0 := by
    simp only [top_withTop]
  rw [lr_dropRows second (by rw [height_withTop]; omega), drop_withTop, drop_withTop, drop_withTop]

/-- Exact coefficient preservation, including vanishing coefficients. -/
theorem lr_padded {v w : ℕ} (γ : Nat.Partition (v+w)) (α : Nat.Partition v)
    (β : Nat.Partition w) (T : ℕ) (h : v+w < T) :
    lr (padded γ (2*T) (by omega)) (padded α T (by omega)) (padded β T (by omega)) =
      lr γ α β := by
  simp only [lr, padded, ofPartition_toPartition, two_mul]
  apply lr_frame
  simp only [card_ofPartition]

end HookLean.Appendix
