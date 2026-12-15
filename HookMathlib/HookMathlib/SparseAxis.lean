import HookLean.SparseInput
import HookMathlib.ExpansionAxis
import HookMathlib.Ends

/-!
# Inverting strictly decreasing Frobenius coordinates

For each side, the length of the corresponding row or column is
the saved coordinate plus the diagonal position (numbered from one).
Subtract the full Durfee square to obtain the two extension lists.
-/

noncomputable section
namespace HookLean.Sparse
open Young YoungDiagram Paired

private def coord (a : Axis) (b : Bool) (i : Fin a.length) :=
  if b then a[i.val].2 else a[i.val].1

private theorem decreasing {a : Axis} (ha : valid a = true) (b : Bool) :
    StrictAnti (coord a b) := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.pairwise_iff_getElem,
    List.length_map, List.getElem_map] at ha
  intro i j hij
  cases b
  · exact ha.1.2 _ _ i.isLt j.isLt hij
  · exact ha.2 _ _ i.isLt j.isLt hij

private theorem line_anti {r : ℕ} {v : Fin r → ℕ} (hv : StrictAnti v) :
    Antitone fun i => v i + i.val + 1 := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
    apply Fin.antitone_iff_succ_le.mpr
    intro i
    have := Fin.strictAnti_iff_succ_lt.mp hv i
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega

private theorem line_ge {r : ℕ} {v : Fin r → ℕ} (hv : StrictAnti v) (i : Fin r) :
    r ≤ v i + i.val + 1 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    have h := line_anti hv (Fin.le_last i)
    simp only [Fin.val_last] at h
    omega

private def extensions (a : Axis) (ha : valid a = true) : Ends a.length where
  len p := coord a p.1 p.2 + p.2.val + 1 - a.length
  anti b _ _ h := Nat.sub_le_sub_right (line_anti (decreasing ha b) h) _

private theorem diag_entry (a : Axis) (ha : valid a = true) (i : Fin a.length) :
    let D := (extensions a ha).diagram
    (D.armLength (i.val,i.val),D.legLength (i.val,i.val)) = a[i.val] := by
  dsimp only
  rw [armLength_def, legLength_def]
  dsimp only
  rw [Ends.row, Ends.col]
  have hp := line_ge (decreasing ha false) i
  have hq := line_ge (decreasing ha true) i
  simp only [extensions, coord, Bool.false_eq_true, ↓reduceIte] at *
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem inverse_axis (a : Axis) (ha : valid a = true) :
    axis ((extensions a ha).shape rfl) = a := by
  rw [axis, Ends.of_shape]
  apply List.ext_getElem
  · rw [length_frobeniusCoordinates, Ends.rank_diagram]
  · intro i hi hj
    rw [getElem_frobeniusCoordinates]
    exact diag_entry a ha ⟨i,hj⟩

theorem valid_axis {n : ℕ} (μ : n.Partition) (hn : 0 < n) : valid (axis μ) = true := by
  have hp : (axis μ).isEmpty = false := by
    cases h : axis μ with
    | nil =>
      have hs := size_axis μ
      rw [h] at hs
      exact (hn.ne' hs.symm).elim
    | cons => rfl
  simp [valid, hp, decreasing_arms, decreasing_legs]

theorem axis_exists (a : Axis) (ha : valid a = true) {n : ℕ} (hs : size a = n) :
    ∃! μ : n.Partition, axis μ = a := by
  have h := size_axis ((extensions a ha).shape rfl)
  rw [inverse_axis, hs] at h
  clear hs
  subst n
  refine ⟨(extensions a ha).shape rfl,inverse_axis a ha,fun μ hμ => ?_⟩
  exact ofPartition_injective (frobeniusCoordinates_injective (hμ.trans (inverse_axis a ha).symm))

end HookLean.Sparse
