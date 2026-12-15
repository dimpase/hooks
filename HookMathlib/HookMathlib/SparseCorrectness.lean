import HookMathlib.SparseRows
import HookMathlib.SparseAxis
import HookMathlib.GrowthKronecker
import HookMathlib.ExpansionJT

/-!
# Correctness of the compiled sparse calculator

Theorems for the library entry points identify the values with complex
Specht multiplicities. The input theorems identify the partition for
each accepted argument, with either text convention. The sparse solver
has no assumptions about hash distribution or multiplication prices.
-/

noncomputable section
namespace HookLean.Sparse
open Young Paired YoungDiagram

variable {n : ℕ}

theorem single_correct (μ ν ξ : n.Partition) :
    single (Young.axis μ) (Young.axis ν) (Young.axis ξ) = (kronecker μ ν ξ : ℤ) := by
  rw [single_eq, size_axis, Growth.signedFormula_all]

theorem hooks_correct (μ ν : n.Partition) (hn : 0 < n) :
    hooks (Young.axis μ) (Young.axis ν) =
      List.ofFn fun t : Fin n => (kronecker μ ν (hookPartition n t t.isLt) : ℤ) := by
  rw [hooks_eq, size_axis, Young.allHooks_correct μ ν hn.ne']

/-- Agreement of the two executable methods on every triple of row lists. -/
theorem single_eq_jacobi_trudi (μ ν ξ : n.Partition) :
    single (fromRows (ofPartition μ).rowLens) (fromRows (ofPartition ν).rowLens)
        (fromRows (ofPartition ξ).rowLens) =
      fromSamples n (jtSample (ofPartition μ).rowLens) (jtSample (ofPartition ν).rowLens)
        (jtSample (ofPartition ξ).rowLens) := by
  rw [fromRows_axis, fromRows_axis, fromRows_axis, single_correct, JT.fromSamples_kronecker]

theorem rows_valid (a : List ℕ) (ha : validRows a = true) : valid (fromRows a) = true := by
  rw [checked_rows a ha]
  apply valid_axis
  cases a with
  | nil => simp [validRows] at ha
  | cons x xs =>
    simp only [validRows, Bool.and_eq_true, List.all_cons, decide_eq_true_eq] at ha
    have := ha.1.2.1
    rw [List.sum_cons]
    omega

theorem parse_valid {s : String} {a : Axis} (h : parse s = some a) : valid a = true := by
  unfold parse at h
  split at h
  · simp [Option.bind_eq_some_iff, guard] at h
    obtain ⟨v,_,hv,rfl⟩ := h
    exact rows_valid v hv
  · simp [Option.bind_eq_some_iff, guard] at h
    grind
  · contradiction

theorem valid_pos (a : Axis) (ha : valid a = true) : 0 < size a := by
  cases a with
  | nil => simp [valid] at ha
  | cons x xs => simp [size]

/-- The two- and three-argument interfaces enforce these same-size
conditions after parsing. -/
theorem parsed_axis {s : String} {a : Axis} (h : parse s = some a) (hs : size a = n) :
    0 < n ∧ ∃! μ : n.Partition, Young.axis μ = a :=
  ⟨hs ▸ valid_pos a (parse_valid h),axis_exists a (parse_valid h) hs⟩

end HookLean.Sparse
