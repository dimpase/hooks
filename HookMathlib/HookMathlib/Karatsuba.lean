import HookLean.KaratsubaCost
import HookMathlib.StreamAlgorithm

/-!
# An unconditional subquadratic alternative for one coefficient

Use the three-product multiplier in the balanced algorithm, first
on the original binary coordinates and then on one delimited binary
string. The cost is bounded by a rank factor times 3^b(L), with
b(L) = ⌈log₂(L+1)⌉ and L the input size parameter of Theorem 1.1.
-/

noncomputable section
namespace HookLean.Young
open BinaryWord BitModel TreeWork

variable {n : ℕ} {x y z : Packed.Bits.Axis} {μ ν ξ : Nat.Partition n}

theorem binary_karatsuba_le {f : Multiplier} {C : ℕ} (hm : Contract f (karaPrice C))
    (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    let j := Binary.bound x y z
    (Binary.fast f x y z).2 ≤ (Binary.overhead j + karatsubaFactor C j) * kara (bits n) := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hf⟩ := h.dm
  have hj := Binary.positive x y z
  have ht := le_kara (bits n)
  apply Binary.run_le (Binary.product f) Output.format h ht
  · rw [Binary.product_eq]
    exact karatsuba_le hm _ hj _ _ _ hd he hf n
  · rw [product_word hm hn hj hd he hf]
    exact (Binary.emit_single _ _ _ _ (width_value hn hj hd he hf) ht).2

/-- The charge includes input normalisation and unsigned binary output. -/
theorem binary_karatsuba_algorithm :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        ∀ x y z, Input.Represents x (axis μ) → Input.Represents y (axis ν) →
          Input.Represents z (axis ξ) →
        let v := Binary.fast karatsuba x y z
        v.1 = Binary.digits (kronecker μ ν ξ) ∧
          v.2 ≤ 2^(A*(k*Nat.clog 2 (k+1))) * 3^(Nat.clog 2 (Nat.clog 2 (n+1)+1)) := by
  obtain ⟨A,hA⟩ := Binary.overhead_rank.add (karatsuba_rank 4100)
  refine ⟨A, fun k n hk hn μ ν ξ hμ hν hξ x y z hx hy hz => ?_⟩
  have hj := (Binary.bounds hx hy hz hk (by rwa [length_axis]) (by rwa [length_axis])
    (by rwa [length_axis])).2.2.2
  rw [← bits_eq_clog hk, ← bits_eq_clog hn, ← bits_eq_clog (show 0 < bits n from Nat.succ_pos _)]
  exact ⟨binary_fast karatsuba_contract hn hx hy hz,
    (binary_karatsuba_le (C := 4100) karatsuba_contract hn hx hy hz).trans
      (Nat.mul_le_mul_right _ ((hA _ (Binary.positive x y z)).trans (Binary.exp_mono A hj)))⟩

open BitStream

/-- One binary input, one binary answer and a bound on all charged operations. -/
theorem stream_karatsuba :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      let L := Nat.clog 2 (n+1)
      let K := 2^(A*(k*Nat.clog 2 (k+1)))
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        Returns (BitStream.fast karatsuba (tripleInput μ ν ξ)) [kronecker μ ν ξ]
          (K*3^(Nat.clog 2 (L+1))) := by
  obtain ⟨A,hA⟩ := binary_karatsuba_algorithm
  have hr : BitModel.RankBound (fun k => 2^(A*(k*bits k))) := ⟨A, fun _ _ => le_rfl⟩
  obtain ⟨B,hB⟩ := rate_rank hr
  refine ⟨B, fun k n hk hn μ ν ξ hm hu hx => ?_⟩
  have hv := (hA k n hk hn μ ν ξ hm hu hx _ _ _ (Input.represents_raw _)
    (Input.represents_raw _) (Input.represents_raw _)).2
  refine ⟨stream_fast karatsuba_contract μ ν ξ hn,
    written_run (Binary.fast karatsuba) (Input.raw (axis μ)) (Input.raw (axis ν))
      (Input.raw (axis ξ)), ?_⟩
  rw [← bits_eq_clog hk, ← bits_eq_clog hn, ← bits_eq_clog (show 0 < bits n from Nat.succ_pos _)] at hv ⊢
  exact (run_bound (Binary.fast karatsuba) (stream_fits hm) (stream_fits hu) (stream_fits hx)
    (digits_le (Binary.product karatsuba) _ _ _) hv (le_kara _)).trans
      (Nat.mul_le_mul_right _ (hB k hk))

/-- For fixed rank the total charge is little-o of the square of the
input bit-length parameter, uniformly in all three partitions. -/
theorem stream_subquadratic {k : ℕ} (hk : 0 < k) (B : ℕ) :
    ∃ L₀ : ℕ, ∀ n : ℕ, 0 < n →
      let L := Nat.clog 2 (n+1)
      L₀ ≤ L →
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        B * (BitStream.fast karatsuba (tripleInput μ ν ξ)).2 < L^2 := by
  obtain ⟨A,hA⟩ := stream_karatsuba
  let K := 2^(A*(k*Nat.clog 2 (k+1)))
  refine ⟨2^(12*(B*K)), fun n hn hL μ ν ξ hm hu hx => ?_⟩
  have hr := (hA k n hk hn μ ν ξ hm hu hx).cost
  let L := Nat.clog 2 (n+1)
  have hp : 0 < L := by rw [show L = bits n from (bits_eq_clog hn).symm]; exact Nat.succ_pos _
  apply lt_of_le_of_lt (Nat.mul_le_mul_left B hr)
  rw [← Nat.mul_assoc B, ← bits_eq_clog hp]
  exact kara_subquadratic hL

end HookLean.Young
