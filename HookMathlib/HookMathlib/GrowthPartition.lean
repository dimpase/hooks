import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.Combinatorics.Young.Partitions

/-!
# Partitions growing in rows and columns

The two operations defining the family in §5.2 are implemented separately.
We add rows componentwise with zeros beyond the last row, and take multiset
sums of parts to form the union. Conjugation turns the latter operation into
componentwise addition of column lengths.
-/

namespace HookLean.Growth
open YoungDiagram

variable {l a z : ℕ}

/-- Add the rows of `t` copies of `A` to those of `L`, padding with zeros. -/
private def addRows (L A : YoungDiagram) (t : ℕ) : YoungDiagram :=
  ofRowLensFin (fun i : Fin (max (L.colLen 0) (A.colLen 0)) =>
    L.rowLen i + t * A.rowLen i)
    (fun _ _ h => Nat.add_le_add (L.rowLen_anti _ _ h)
      (Nat.mul_le_mul_left _ (A.rowLen_anti _ _ h)))

private theorem rowLen_addRows (L A : YoungDiagram) (t i : ℕ) :
    (addRows L A t).rowLen i = L.rowLen i + t * A.rowLen i := by
  unfold addRows
  by_cases hi : i < max (L.colLen 0) (A.colLen 0)
  · exact rowLen_ofRowLensFin _ _ ⟨i, hi⟩
  · trans 0
    · exact rowLen_ofRowLensFin_eq_zero_of_le _ _ (le_of_not_gt hi)
    rw [rowLen_eq_zero_iff.mpr (show L.colLen 0 ≤ i by omega),
      rowLen_eq_zero_iff.mpr (show A.colLen 0 ≤ i by omega), Nat.mul_zero, Nat.add_zero]

private theorem card_addRows (L A : YoungDiagram) (t : ℕ) :
    (addRows L A t).card = L.card + t * A.card := by
  let N := max (L.colLen 0) (A.colLen 0)
  rw [card_eq_sum_range_rowLen _ (show (addRows L A t).colLen 0 ≤ N from
    colLen_zero_ofRowLensFin_le _ _),
    L.card_eq_sum_range_rowLen (show L.colLen 0 ≤ N from le_max_left _ _),
    A.card_eq_sum_range_rowLen (show A.colLen 0 ≤ N from le_max_right _ _)]
  simp only [rowLen_addRows, Finset.sum_add_distrib, Finset.mul_sum]

/-- The partition with rows `μᵢ + t αᵢ`. -/
def addScaled (μ : Nat.Partition l) (α : Nat.Partition a) (t : ℕ) :
    Nat.Partition (l + t*a) :=
  (addRows (ofPartition μ) (ofPartition α) t).toPartition (by
    rw [card_addRows, card_ofPartition, card_ofPartition])

theorem rowLen_addScaled (μ : Nat.Partition l) (α : Nat.Partition a) (t i : ℕ) :
    (ofPartition (addScaled μ α t)).rowLen i =
      (ofPartition μ).rowLen i + t * (ofPartition α).rowLen i := by
  rw [addScaled, ofPartition_toPartition, rowLen_addRows]

/-- Multiply every part by `t`, with no remaining parts at `t = 0`. -/
def scale (ζ : Nat.Partition z) (t : ℕ) : Nat.Partition (t*z) :=
  (addRows ⊥ (ofPartition ζ) t).toPartition (by
    rw [card_addRows, card_ofPartition, show (⊥ : YoungDiagram).card = 0 by rfl, Nat.zero_add])

theorem rowLen_scale (ζ : Nat.Partition z) (t i : ℕ) :
    (ofPartition (scale ζ t)).rowLen i = t * (ofPartition ζ).rowLen i := by
  rw [scale, ofPartition_toPartition, rowLen_addRows, rowLen_bot, Nat.zero_add]

/-- Multiset union of parts. Equal parts are retained with full multiplicity. -/
def merge (μ : Nat.Partition l) (ν : Nat.Partition z) : Nat.Partition (l+z) where
  parts := μ.parts + ν.parts
  parts_pos h := (Multiset.mem_add.mp h).elim μ.parts_pos ν.parts_pos
  parts_sum := by rw [Multiset.sum_add, μ.parts_sum, ν.parts_sum]

theorem colLen_merge (μ : Nat.Partition l) (ν : Nat.Partition z) (i : ℕ) :
    (ofPartition (merge μ ν)).colLen i =
      (ofPartition μ).colLen i + (ofPartition ν).colLen i := by
  simp only [colLen_ofPartition, merge, Multiset.filter_add, Multiset.card_add]

/-- Simultaneous row and column growth, `(μ + t α) ∪ (t ζ)'`. -/
def growing (μ : Nat.Partition l) (α : Nat.Partition a) (ζ : Nat.Partition z) (t : ℕ) :
    Nat.Partition (l + t*a + t*z) :=
  merge (addScaled μ α t) (scale ζ t).conjugate

theorem growing_parts (μ : Nat.Partition l) (α : Nat.Partition a) (ζ : Nat.Partition z)
    (t : ℕ) : (growing μ α ζ t).parts =
      (addScaled μ α t).parts + (scale ζ t).conjugate.parts := rfl

theorem colLen_growing (μ : Nat.Partition l) (α : Nat.Partition a) (ζ : Nat.Partition z)
    (t i : ℕ) :
    (ofPartition (growing μ α ζ t)).colLen i =
      (ofPartition (addScaled μ α t)).colLen i + t * (ofPartition ζ).rowLen i := by
  rw [growing, colLen_merge, Nat.Partition.conjugate, ofPartition_toPartition,
    colLen_transpose, rowLen_scale]

end HookLean.Growth
