import HookMathlib.Semigroup
import HookMathlib.Transpose
import HookMathlib.Ends

/-!
# Adding rows and columns to both factors

Componentwise addition of the same partition to both arguments
lengthens the arm of the hook. The same is true on columns. We
keep the full injection, since strictness for unequal pairs depends
on distinguishing the resulting two diagrams.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram TauCeti
open HookLean.Semigroup

variable {n m r a : ℕ}

@[simp] theorem rank_hook (ha : a < n) : rank (hookPartition n a ha) = 1 := by
  rw [rank, hookPartition, ofPartition_toPartition, durfeeSize_hookDiagram]

theorem row_indiscrete (m i : ℕ) :
    (ofPartition (Nat.Partition.indiscrete m)).rowLen i = if i = 0 then m else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    rw [ofPartition_indiscrete_succ, rowLen_hookDiagram]
    split_ifs <;> omega

theorem adds_hook (ha : a < n) (m : ℕ) :
    Adds (hookPartition n a ha) (Nat.Partition.indiscrete m)
      (hookPartition (n+m) a (by omega)) := by
  intro i
  rw [row_indiscrete, hookPartition, hookPartition, ofPartition_toPartition,
    ofPartition_toPartition, rowLen_hookDiagram, rowLen_hookDiagram]
  split_ifs <;> omega

theorem lengthen_rows (μ ν : n.Partition) (ha : a < n) (η : m.Partition) :
    kronecker μ ν (hookPartition n a ha) ≤
      kronecker (plus μ η) (plus ν η) (hookPartition (n+m) a (by omega)) :=
  Semigroup.monotone (adds_plus μ η) (adds_plus ν η) (adds_hook ha m) (by
    rw [kronecker_indiscrete, ite_eq_left rfl]; decide)

theorem conjugate_both (μ ν ξ : n.Partition) :
    kronecker μ.conjugate ν.conjugate ξ = kronecker μ ν ξ := by
  rw [← kronecker_rotate ξ, kronecker_conjugate, kronecker_rotate]

def addCols (μ : n.Partition) (η : m.Partition) := (plus μ.conjugate η).conjugate

theorem addCols_injective (η : m.Partition) :
    Function.Injective (fun μ : n.Partition => addCols μ η) := by
  have hc {k : ℕ} : Function.Injective (@Nat.Partition.conjugate k) :=
    Function.Involutive.injective Nat.Partition.conjugate_conjugate
  intro μ ν he
  exact hc (plus_injective η (hc he))

theorem lengthen_cols (μ ν : n.Partition) (ha : a < n) (η : m.Partition) :
    kronecker μ ν (hookPartition n a ha) ≤
      kronecker (addCols μ η) (addCols ν η) (hookPartition (n+m) a (by omega)) := by
  rw [addCols, addCols, conjugate_both, ← conjugate_both μ ν]
  exact lengthen_rows _ _ ha η

/-- A rank bound only depends on the row immediately after the square. -/
theorem rank_le_iff (μ : n.Partition) :
    rank μ ≤ r ↔ (ofPartition μ).rowLen r ≤ r := by
  rw [rank, ← not_lt, ← mk_mem_iff_lt_durfeeSize,
    mem_iff_lt_rowLen, not_lt]

theorem rank_plus_le {μ : n.Partition} {η : m.Partition}
    (hμ : rank μ ≤ r) (hη : (ofPartition η).rowLen r = 0) :
    rank (plus μ η) ≤ r := by
  rw [rank_le_iff, adds_plus μ η r, hη, add_zero]
  exact (rank_le_iff μ).mp hμ

theorem rank_plus_eq {μ : n.Partition} {η : m.Partition}
    (hμ : rank μ ≤ r) (hη : (ofPartition η).rowLen r = 0)
    (hs : ∀ i : Fin r, r ≤ (ofPartition μ).rowLen i + (ofPartition η).rowLen i) :
    rank (plus μ η) = r := by
  apply le_antisymm (rank_plus_le hμ hη)
  by_contra! h
  have hh := hs ⟨_,h⟩
  rw [← adds_plus] at hh
  have hu : (ofPartition (plus μ η)).rowLen (rank (plus μ η)) ≤ rank (plus μ η) :=
    row_after le_rfl
  change r ≤ (ofPartition (plus μ η)).rowLen (rank (plus μ η)) at hh
  omega

/-- New columns below a square leave the first rows unchanged. -/
theorem row_addCols {μ : n.Partition} {η : m.Partition}
    (hμ : rank μ = r) (hη : (ofPartition η).rowLen r = 0) (i : Fin r) :
    (ofPartition (addCols μ η)).rowLen i = (ofPartition μ).rowLen i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← mem_iff_lt_rowLen, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, mem_iff_lt_colLen,
    addCols, ofPartition_conjugate, colLen_transpose, adds_plus, ofPartition_conjugate,
    rowLen_transpose]
  by_cases hj : j < r
  · have : r ≤ (ofPartition μ).colLen j := rank_le_line hμ (true,⟨j,hj⟩)
    omega
  · have := (ofPartition η).rowLen_anti r j (by omega)
    omega

theorem row_gap_eq {μ : n.Partition} {η : m.Partition}
    (hμ : rank μ = r) (hη : (ofPartition η).rowLen r = 0)
    (h : rank (addCols μ η) = r) (i : Fin r) :
    gap (ofPartition (addCols μ η)) (false,i) = gap (ofPartition μ) (false,i) := by
  rw [gap_eq h, gap_eq hμ]
  simp only [nextEnd, extension, line, Bool.false_eq_true, ↓reduceIte, row_addCols hμ hη]
  split
  · rename_i hi
    rw [row_addCols hμ hη ⟨_,hi⟩]
  · rfl

end HookLean.Young
