import HookMathlib.GrowthPartition
import HookMathlib.ExpansionAxis

/-!
# Stabilization of the Durfee square and affine row and column lengths

All indices here are zero-based. In any of the first `t` rows, the
conjugated summand supplies a row of length `ζ.parts.card`. The part of a
column coming from the original row family stops changing once the column
index is less than `t`.
-/

namespace HookLean.Growth
open YoungDiagram

private theorem nat_ext {a b : ℕ} (h : ∀ i, i < a ↔ i < b) : a = b := by
  have := h a
  have := h b
  omega

variable {l a z : ℕ} (μ : Nat.Partition l) (α : Nat.Partition a) (ζ : Nat.Partition z)

/-- A uniform bound for the Durfee size, also a threshold for affine growth. -/
def cutoff : ℕ := max (max μ.parts.card α.parts.card) ζ.parts.card

theorem rowLen_growing {t i : ℕ} (hi : i < t) :
    (ofPartition (growing μ α ζ t)).rowLen i =
      max ((ofPartition μ).rowLen i + t * (ofPartition α).rowLen i) ζ.parts.card := by
  apply nat_ext
  intro j
  rw [← mem_iff_lt_rowLen, mem_iff_lt_colLen, colLen_growing, ← rowLen_addScaled,
    lt_max_iff, ← mem_iff_lt_rowLen, mem_iff_lt_colLen, ← rowLen_ofPartition_pos_iff]
  by_cases h : (ofPartition ζ).rowLen j = 0
  · rw [h, Nat.mul_zero]
    omega
  · have := Nat.le_mul_of_pos_right t (Nat.pos_of_ne_zero h)
    omega

theorem colLen_addScaled_stable {s i : ℕ} (hi : i < s) (t : ℕ) :
    (ofPartition (addScaled μ α (s+t))).colLen i =
      (ofPartition (addScaled μ α s)).colLen i := by
  apply nat_ext
  intro j
  rw [← mem_iff_lt_colLen, ← mem_iff_lt_colLen, mem_iff_lt_rowLen, mem_iff_lt_rowLen,
    rowLen_addScaled, rowLen_addScaled]
  by_cases h : (ofPartition α).rowLen j = 0
  · simp only [h, Nat.mul_zero]
  · have := Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero h)
    have := Nat.le_mul_of_pos_right (s+t) (Nat.pos_of_ne_zero h)
    omega

theorem colLen_growing_affine {s i : ℕ} (hi : i < s) (t : ℕ) :
    (ofPartition (growing μ α ζ (s+t))).colLen i =
      (ofPartition (growing μ α ζ s)).colLen i + t * (ofPartition ζ).rowLen i := by
  rw [colLen_growing, colLen_growing, colLen_addScaled_stable μ α hi, Nat.add_mul,
    Nat.add_assoc]

theorem rowLen_growing_affine {s i : ℕ} (hs : ζ.parts.card ≤ s) (hi : i < s) (t : ℕ) :
    (ofPartition (growing μ α ζ (s+t))).rowLen i =
      (ofPartition (growing μ α ζ s)).rowLen i + t * (ofPartition α).rowLen i := by
  rw [rowLen_growing μ α ζ (show i < s + t by omega), rowLen_growing μ α ζ hi, Nat.add_mul]
  by_cases h : (ofPartition α).rowLen i = 0
  · simp only [h, Nat.mul_zero, Nat.add_zero]
  · have := Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero h)
    omega

theorem durfeeSize_growing_le (t : ℕ) :
    (ofPartition (growing μ α ζ t)).durfeeSize ≤ cutoff μ α ζ := by
  let d := cutoff μ α ζ
  have hμ : (ofPartition μ).rowLen d = 0 := by
    rw [rowLen_eq_zero_iff, colLen_zero_ofPartition]
    exact le_trans (le_max_left ..) (le_max_left ..)
  have hα : (ofPartition α).rowLen d = 0 := by
    rw [rowLen_eq_zero_iff, colLen_zero_ofPartition]
    exact le_trans (le_max_right ..) (le_max_left ..)
  have hζ : (ofPartition ζ).rowLen d = 0 := by
    rw [rowLen_eq_zero_iff, colLen_zero_ofPartition]
    exact le_max_right ..
  apply le_of_not_gt
  intro h
  have hm := (mk_mem_iff_lt_durfeeSize (ofPartition (growing μ α ζ t)) d).mpr h
  rw [mem_iff_lt_colLen, colLen_growing, hζ, Nat.mul_zero, Nat.add_zero,
    ← mem_iff_lt_colLen, mem_iff_lt_rowLen, rowLen_addScaled, hμ, hα, Nat.mul_zero] at hm
  omega

theorem durfeeSize_growing_stable {s : ℕ} (hs : cutoff μ α ζ ≤ s) (t : ℕ) :
    (ofPartition (growing μ α ζ (s+t))).durfeeSize =
      (ofPartition (growing μ α ζ s)).durfeeSize := by
  apply nat_ext
  intro i
  by_cases hi : i < s
  · rw [← mk_mem_iff_lt_durfeeSize, ← mk_mem_iff_lt_durfeeSize,
      mem_iff_lt_colLen, mem_iff_lt_colLen, colLen_growing, colLen_growing,
      colLen_addScaled_stable μ α hi]
    by_cases h : (ofPartition ζ).rowLen i = 0
    · simp only [h, Nat.mul_zero]
    · have := Nat.le_mul_of_pos_right s (Nat.pos_of_ne_zero h)
      have := Nat.le_mul_of_pos_right (s+t) (Nat.pos_of_ne_zero h)
      omega
  · have := durfeeSize_growing_le μ α ζ s
    have := durfeeSize_growing_le μ α ζ (s+t)
    omega

end HookLean.Growth
