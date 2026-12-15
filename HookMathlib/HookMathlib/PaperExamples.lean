import HookLean.CarryExample
import HookMathlib.Cubic
import HookMathlib.ExtremalWitness
import HookMathlib.SparseRows
import HookMathlib.AppendixFrame

/-!
# Worked examples in the manuscript

The partition names in the examples are identified by their row
lists. The character values refer to complex Specht multiplicities.
-/

noncomputable section
namespace HookLean
open YoungDiagram Young

namespace Young

/-- The input of the example in Section 1.2. -/
def twoOne := hookPartition 3 1 (by decide)

theorem rows_twoOne : (ofPartition twoOne).rowLens = [2,1] := by
  rw [twoOne, hook_rows]
  rfl

theorem axes_twoOne : axis twoOne = [(1,1)] := by
  rw [twoOne, axis_hook]

theorem hooks_twoOne :
    (List.ofFn fun i : Fin 3 => (kronecker twoOne twoOne (hookPartition 3 i i.isLt) : ℤ)) =
      [1,1,1] := by
  rw [← allHooks_correct twoOne twoOne (by decide), axes_twoOne]
  decide +kernel

/-- Figure 1 with both coordinate conventions. -/
theorem figure_one :
    (ofPartition (fourEqual 2)).rowLens = [6,4,2,2,1,1] ∧
    axis (fourEqual 2) = [(5,5),(2,2)] ∧
    (∀ p : Side 2, extension (ofPartition (fourEqual 2)) p = if p.2 = 0 then 4 else 2) ∧
    (∀ p : Side 2, gap (ofPartition (fourEqual 2)) p = 2) := by
  refine ⟨by rw [fourEqual_rows]; rfl, ?_, ?_, fourEqual_gap 2⟩
  · rw [← Sparse.fromRows_axis, fourEqual_rows]
    rfl
  · intro p
    rw [fourEqual, Ends.of_shape, Ends.extension_eq]
    rcases p with ⟨b,i⟩
    fin_cases i <;> rfl

end Young

namespace Appendix

/-- The explicit row list of the padded partition. Read missing rows
of the inner diagram as zero and add one to each. -/
theorem rows_padded {u : ℕ} (ρ : Nat.Partition u) (T : ℕ) (h : u < T) :
    (ofPartition (padded ρ T h)).rowLens =
      (T+1) :: (List.range (T-1)).map (fun i => (ofPartition ρ).rowLens.getD i 0 + 1) := by
  rw [padded, ofPartition_toPartition]
  apply List.ext_getElem
  · rw [length_rowLens, height_frame, List.length_cons, List.length_map, List.length_range]
    omega
  intro i hi hj
  rw [get_rowLens]
  rw [length_rowLens, height_frame] at hi
  cases i with
  | zero => exact top_frame ..
  | succ i =>
    rw [List.getElem_cons_succ, List.getElem_map, List.getElem_range, getD_rowLens,
      rest_frame _ _ _ hi]

theorem padding_example :
    (ofPartition (padded twoOne 5 (by decide))).rowLens = [6,3,2,1,1] := by
  rw [rows_padded, rows_twoOne]
  rfl

/-- The three diagrams in the last figure. The letters in Lean are
zero-based, so the displayed ones, twos and threes have indices 0,1,2. -/
theorem filling_example (j : Fin 3) :
    let T := (cubicEquiv 2 (by decide)).symm j
    let counts := T.val.rowCount
    [counts 0 0,counts 1 0,counts 1 1,counts 2 0,counts 2 1,counts 2 2] =
      [6,2-j.val,4+j.val,j.val,2-j.val,4] := by
  simp [cubicEquiv, Valid.tableau_counts, Cubic.counts, Cubic.point]

end Appendix
end HookLean
