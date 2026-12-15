import HookLean.Paired
import TauCeti.Combinatorics.Young.FrobeniusCoordinates
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

/-!
# From a partition to the algorithm's input

The algorithm uses the arm and leg lengths of the diagonal cells, excluding
the cells themselves. These are the Frobenius coordinates in Tau Ceti.
-/

namespace HookLean.Young

open Paired TauCeti YoungDiagram

variable {n : ℕ}

/-- Input to the paired equations for a partition of `n`. -/
def axis (μ : Nat.Partition n) : Axis := (ofPartition μ).frobeniusCoordinates

theorem length_axis (μ : Nat.Partition n) :
    (axis μ).length = (ofPartition μ).durfeeSize :=
  (ofPartition μ).length_frobeniusCoordinates

theorem axis_ofFn (μ : Nat.Partition n) :
    axis μ = List.ofFn (fun i : Fin (ofPartition μ).durfeeSize =>
      ((ofPartition μ).armLength (i, i), (ofPartition μ).legLength (i, i))) := by
  apply List.ext_getElem
  · simp [axis]
  · intro i h h'
    simp [axis]

theorem size_axis (μ : Nat.Partition n) : size (axis μ) = n := by
  rw [axis_ofFn, size, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, ← hookLength_def]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ofPartition μ).hookLength (i, i)),
    ← card_eq_sum_hookLength_diag, card_ofPartition]

theorem decreasing_arms (μ : Nat.Partition n) :
    ((axis μ).map Prod.fst).Pairwise (· > ·) :=
  (ofPartition μ).sortedGT_map_fst_frobeniusCoordinates.pairwise

theorem decreasing_legs (μ : Nat.Partition n) :
    ((axis μ).map Prod.snd).Pairwise (· > ·) :=
  (ofPartition μ).sortedGT_map_snd_frobeniusCoordinates.pairwise

/-- The partition `(n-t, 1^t)` for the leg of length `t`. -/
def hookPartition (n t : ℕ) (ht : t < n) : Nat.Partition n :=
  (hookDiagram (n - 1 - t) t).toPartition (by rw [card_hookDiagram]; omega)

theorem axis_hook {t : ℕ} (ht : t < n) :
    axis (hookPartition n t ht) = Paired.hook n t := by
  rw [axis, hookPartition, ofPartition_toPartition, frobeniusCoordinates_hookDiagram]

end HookLean.Young
