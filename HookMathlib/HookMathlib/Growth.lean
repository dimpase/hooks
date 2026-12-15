import HookMathlib.AffineAxis
import HookMathlib.GrowthRows

/-!
# Simultaneous growth gives an affine path of Frobenius coordinates

Starting at the maximum number of parts in the three input partitions,
the Durfee size is fixed. Each arm length has slope given by the
corresponding part of the row direction and each leg length has slope
given by the corresponding part of the column direction. All coordinates
at this starting point are already nonnegative. The argument also applies
to empty partitions and zero directions.
-/

namespace HookLean.Growth
open YoungDiagram

variable {l a z : ℕ} (μ : Nat.Partition l) (α : Nat.Partition a) (ζ : Nat.Partition z)

/-- Coordinates at time `s` together with the slopes from the two directions. -/
def path (s : ℕ) : Path :=
  let D := ofPartition (growing μ α ζ s)
  List.ofFn (fun i : Fin D.durfeeSize =>
    ((D.armLength (i, i), (ofPartition α).rowLen i),
     (D.legLength (i, i), (ofPartition ζ).rowLen i)))

theorem path_length (s : ℕ) :
    (path μ α ζ s).length = (ofPartition (growing μ α ζ s)).durfeeSize := by
  simp only [path, List.length_ofFn]

theorem path_length_le (s : ℕ) : (path μ α ζ s).length ≤ cutoff μ α ζ := by
  rw [path_length]
  exact durfeeSize_growing_le ..

theorem armLength_growing {s i : ℕ} (hs : cutoff μ α ζ ≤ s)
    (hi : i < (ofPartition (growing μ α ζ s)).durfeeSize) (t : ℕ) :
    (ofPartition (growing μ α ζ (s+t))).armLength (i, i) =
      (ofPartition (growing μ α ζ s)).armLength (i, i) + t * (ofPartition α).rowLen i := by
  have hist := hi.trans_le ((durfeeSize_growing_le μ α ζ s).trans hs)
  have hm := mem_iff_lt_rowLen.mp ((mk_mem_iff_lt_durfeeSize _ i).mpr hi)
  have hz : ζ.parts.card ≤ s := (le_max_right ..).trans hs
  simp only [armLength_def, rowLen_growing_affine μ α ζ hz hist]
  omega

theorem legLength_growing {s i : ℕ} (hs : cutoff μ α ζ ≤ s)
    (hi : i < (ofPartition (growing μ α ζ s)).durfeeSize) (t : ℕ) :
    (ofPartition (growing μ α ζ (s+t))).legLength (i, i) =
      (ofPartition (growing μ α ζ s)).legLength (i, i) + t * (ofPartition ζ).rowLen i := by
  have hist := hi.trans_le ((durfeeSize_growing_le μ α ζ s).trans hs)
  have hm := mem_iff_lt_colLen.mp ((mk_mem_iff_lt_durfeeSize _ i).mpr hi)
  simp only [legLength_def, colLen_growing_affine μ α ζ hist]
  omega

/-- The axis used by the algorithm agrees with the affine path, starting
at any common time late enough for stabilization. -/
theorem growing_axis_of_le {s : ℕ} (hs : cutoff μ α ζ ≤ s) (t : ℕ) :
    Young.axis (growing μ α ζ (s+t)) = eval (path μ α ζ s) t := by
  rw [Young.axis_ofFn]
  apply List.ext_getElem
  · simp only [List.length_ofFn, eval, List.length_map, path_length,
      durfeeSize_growing_stable μ α ζ hs]
  · intro i _ hi
    simp only [eval, List.length_map, path_length] at hi
    simp only [List.getElem_ofFn, eval, path, List.getElem_map,
      armLength_growing μ α ζ hs hi, legLength_growing μ α ζ hs hi]

theorem growing_axis :
    ∃ (T : ℕ) (p : Path), ∀ t, Young.axis (growing μ α ζ (T+t)) = eval p t :=
  ⟨cutoff μ α ζ, path μ α ζ (cutoff μ α ζ), growing_axis_of_le μ α ζ le_rfl⟩

end HookLean.Growth
