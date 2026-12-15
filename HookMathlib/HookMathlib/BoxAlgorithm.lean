import HookLean.BoxCost
import HookMathlib.BinaryAlgorithm

/-!
# The explicit state and permutation factors in Section 4

The direct and hook-list programs use ordered scans of the carry tables.
Their cost has just one factor for the temporary box. We retain the
three actual ranks in this factor and in the number of permutations.
The polynomial below includes the binary counters and input and output.
-/

namespace HookLean.BitModel
open TreeWork

private theorem base_polynomial {k : ℕ} (hk : 0 < k) : base k ≤ 80000000*k^6 := by
  have h₂ : k ≤ k^2 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
  have h₃ : k^2 ≤ k^3 := Nat.pow_le_pow_right hk (by decide)
  have h₄ : k^4 ≤ k^6 := Nat.pow_le_pow_right hk (by decide)
  have hb : bits k ≤ 2*k := by unfold bits; have := Nat.log2_le_self k; omega
  have hw : addressBits k+1 ≤ 56*k^2 := by
    have h := Nat.mul_le_mul_right (15*k) hb
    rw [show 2*k*(15*k) = 30*k^2 by ring] at h
    unfold addressBits
    omega
  have hr : OutputBound.rate k+2 ≤ 19*k^3 := by
    have h := Nat.mul_le_mul_right (3*k) hb
    rw [show 2*k*(3*k) = 6*k^2 by ring] at h
    unfold OutputBound.rate
    omega
  have hl : 6*k+1 ≤ 7*k := by omega
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hl 2) (Nat.pow_le_pow_left hw 2)
  have h := Nat.mul_le_mul hl hr
  rw [show (7*k)^2 * (56*k^2)^2 = 153664*k^6 by ring] at h₁
  rw [show 7*k*(19*k^3) = 133*k^4 by ring] at h
  unfold base localBase
  omega

private theorem setup_polynomial {k : ℕ} (hk : 0 < k) :
    PlanWork.budget k + (1 + (18*(8*k^3+3*k)+66)) ≤ 533*k^4 := by
  have h₂ : k ≤ k^2 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
  have h₃ : k^2 ≤ k^3 := Nat.pow_le_pow_right hk (by decide)
  have h₄ : k^3 ≤ k^4 := Nat.pow_le_pow_right hk (by decide)
  have h₁ := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 2
  have hc := Nat.mul_le_mul (show 8*k^3+3*k+1 ≤ 12*k^3 by omega)
    (show 6*k+8 ≤ 14*k by omega)
  have hm := Nat.mul_le_mul_left (6*k) (show 6*k+3 ≤ 9*k by omega)
  rw [show (2*k)^2 = 4*k^2 by ring] at h₁
  rw [show 12*k^3*(14*k) = 168*k^4 by ring] at hc
  rw [show 6*k*(9*k) = 54*k^2 by ring] at hm
  unfold PlanWork.budget PlanWork.axisCost PlanWork.maxCompile
  rw [← Nat.pow_two k]
  omega

theorem box_polynomial {k : ℕ} (hk : 0 < k) :
    Binary.overhead k + boxPrice k ≤ 2^36*k^10 := by
  have hb := base_polynomial hk
  have h := Nat.mul_le_mul (setup_polynomial hk) hb
  rw [show 533*k^4*(80000000*k^6) = 42640000000*k^10 by ring] at h
  have h₁ : k ≤ k^2 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 2)
  have h₂ : k^2 ≤ k^6 := Nat.pow_le_pow_right hk (by decide)
  have h₃ : k^6 ≤ k^10 := Nat.pow_le_pow_right hk (by decide)
  have hc := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 2
  rw [show (2*k)^2 = 4*k^2 by ring] at hc
  unfold Binary.overhead Binary.scanCost Input.factor Output.factor boxPrice
  omega

theorem box_bound {j k : ℕ} (hj : 0 < j) (hjk : j ≤ k) (d e f : ℕ) :
    Binary.overhead j + boxFactor j d e f ≤
      d.factorial * e.factorial * f.factorial * (16*k^2)^(2*(d+e+f)) * (2^36*k^10) := by
  let B := fact d * fact e * fact f * boxSize j d e f
  have hp : 0 < B := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _))
    (fact_pos _)) (boxSize_pos hj _ _ _)
  have hw : boxSize j d e f ≤ (16*k^2)^(2*(d+e+f)) := by
    unfold boxSize
    rw [← Nat.mul_assoc]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hjk _)) _
  apply Nat.le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left (Binary.overhead j) hp) _)
  change B * _ + B * _ ≤ _
  rw [← Nat.mul_add]
  simp only [← Symmetric.fact_eq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) (Nat.le_trans (box_polynomial hj)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hjk _)))

end HookLean.BitModel

namespace HookLean.Young
open BitModel TreeWork

variable {k n : ℕ} {μ ν ξ : Nat.Partition n} {x y z : Packed.Bits.Axis}

/-- Section 4, equation (cost), retaining the actual number of
coordinates and permutation triples. -/
theorem binary_single_boxes (hn : 0 < n) (hk : 0 < k) (hμ : rank μ ≤ k) (hν : rank ν ≤ k)
    (hξ : rank ξ ≤ k) (hx : Input.Represents x (axis μ)) (hy : Input.Represents y (axis ν))
    (hz : Input.Represents z (axis ξ)) :
    let d := rank μ
    let e := rank ν
    let f := rank ξ
    (Binary.single x y z).2 ≤
      d.factorial * e.factorial * f.factorial * (16*k^2)^(2*(d+e+f)) *
        (2^36*k^10) * (bits n)^2 := by
  have h := three_coordinates hx hy hz
  have hj := Binary.positive x y z
  obtain ⟨hd,he,hf,hjk⟩ := Binary.bounds hx hy hz hk (by rwa [length_axis])
    (by rwa [length_axis]) (by rwa [length_axis])
  have ht : bits n ≤ (bits n)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (box_bound hj hjk _ _ _))
  apply Binary.run_le Binary.direct Output.format h ht
  · rw [Binary.direct_eq]
    simpa only [length_axis, rank] using direct_box hj _ _ _ hd he hf n
  · rw [direct_word hn hj hd he hf]
    exact (Binary.emit_single _ _ _ _ (width_value hn hj hd he hf) ht).2

/-- With the last rank fixed at one, the same polynomial covers the
full list of hook coefficients in increasing leg order. -/
theorem binary_hooks_boxes (hn : 0 < n) (hk : 0 < k) (hμ : rank μ ≤ k) (hν : rank ν ≤ k)
    (hx : Input.Represents x (axis μ)) (hy : Input.Represents y (axis ν)) :
    let d := rank μ
    let e := rank ν
    (Binary.hooks x y).2 ≤
      d.factorial * e.factorial * (16*k^2)^(2*(d+e+1)) * (2^36*k^10) * (n*bits n) := by
  have h := two_coordinates hx hy
  have hj := Binary.positive x y []
  obtain ⟨hd,he,_,hjk⟩ := Binary.bounds h.x h.y h.z hk (by rwa [length_axis])
    (by rwa [length_axis]) (Nat.zero_le _)
  have ht := Nat.le_mul_of_pos_left (bits n) hn
  have hb := box_bound hj hjk (rank μ) (rank ν) 1
  rw [Nat.factorial_one, Nat.mul_one] at hb
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ hb)
  apply Binary.run_le Binary.batch Output.formatList h ht
  · rw [Binary.batch_eq]
    simpa only [length_axis, rank] using hooks_box hj _ _ hd he n hn
  · rw [batch_words hn hj hd he]
    exact (Binary.emit_list _ _ _ hn (List.length_ofFn) (width_list hn hj hd he)).2

end HookLean.Young
