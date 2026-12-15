import HookMathlib.DoubleLossTerms

/-!
# Transposing a possible overlap

Conjugation swaps rows with columns. Reindex both axes of the margin
matrix by this involution. The same-kind capacities are unchanged.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram

variable {n k m : ℕ} {μ : n.Partition} {α : k.Partition}

def turn : Equiv.Perm (Side 2) where
  toFun p := (!p.1,p.2)
  invFun p := (!p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp

@[simp] theorem turn_turn (p : Side 2) : turn (turn p) = p := by simp [turn]

theorem gap_turn (μ : n.Partition) (p : Side 2) :
    gap (ofPartition μ.conjugate) p = gap (ofPartition μ) (turn p) := by
  rw [ofPartition_conjugate]
  rcases p with ⟨b,i⟩
  cases b <;> simp [turn, gap, extension, line]

theorem removed_turn (μ : n.Partition) (α : k.Partition) (p : Side 2) :
    removed (ofPartition μ.conjugate) (ofPartition α.conjugate) p =
      removed (ofPartition μ) (ofPartition α) (turn p) := by
  rw [ofPartition_conjugate, ofPartition_conjugate]
  rcases p with ⟨b,i⟩
  cases b <;> simp [turn, removed, line]

theorem Intact.conjugate (h : Intact m (ofPartition μ) (ofPartition α)) :
    Intact m (ofPartition μ.conjugate) (ofPartition α.conjugate) := by
  refine ⟨?_,?_,?_, fun p => ?_⟩
  · rw [ofPartition_conjugate, durfeeSize_transpose, h.outer]
  · rw [ofPartition_conjugate, durfeeSize_transpose, h.inner]
  · rw [ofPartition_conjugate, ofPartition_conjugate]
    exact transpose_le_iff.mpr h.le
  · rw [removed_turn]
    exact h.small _

private def turned (M : Side 2 × Side 2 → ℕ) : Side 2 × Side 2 → ℕ :=
  fun c => M (turn c.1,turn c.2)

private def turnTable (M : CommonTable 2 μ μ α) :
    CommonTable 2 μ.conjugate μ.conjugate α.conjugate := by
  refine ⟨turned M.val, fun p => ?_, fun q _ => ?_, fun _ q h => (h (Finset.mem_univ q)).elim,
    fun p q hpq => ?_⟩
  · rw [removed_turn, ← M.property.rows]
    exact Equiv.sum_comp turn (fun q => M.val (turn p,q))
  · rw [removed_turn, ← M.property.cols (turn q) (Finset.mem_univ _)]
    exact Equiv.sum_comp turn (fun p => M.val (p,turn q))
  · apply M.property.cap (turn p) (turn q)
    intro he
    exact hpq (by simpa [turn] using congrArg Bool.not he)

theorem table_card_conjugate (μ : n.Partition) (α : k.Partition) :
    Nat.card (CommonTable 2 μ.conjugate μ.conjugate α.conjugate) =
      Nat.card (CommonTable 2 μ μ α) := by
  have hle {μ : n.Partition} {α : k.Partition} :
      Nat.card (CommonTable 2 μ μ α) ≤ Nat.card (CommonTable 2 μ.conjugate μ.conjugate α.conjugate) := by
    apply Nat.card_le_card_of_injective turnTable
    intro M N he
    refine Subtype.ext (funext fun ⟨p,q⟩ => ?_)
    have h := congrArg (fun X : CommonTable 2 μ.conjugate μ.conjugate α.conjugate =>
      X.val (turn p,turn q)) he
    change M.val (turn (turn p),turn (turn q)) = N.val (turn (turn p),turn (turn q)) at h
    rwa [turn_turn, turn_turn] at h
  refine le_antisymm ?_ hle
  simpa only [Nat.Partition.conjugate_conjugate] using
    hle (μ := μ.conjugate) (α := α.conjugate)

end HookLean.Young.Loss
