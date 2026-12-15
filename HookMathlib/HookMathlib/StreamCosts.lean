import HookMathlib.StreamAlgorithm
import HookMathlib.Schoolbook

/-!
# Multiplication alternatives and sharp output order on bit strings

The two balanced programs differ only in the scalar multiplication
routine. The list program does not call either. Its worst-case lower
bound counts the lengths of the strings it actually returns.
-/

noncomputable section
namespace HookLean.Young
open BitStream TreeWork BinaryWord

/-- The faster bound only needs the unsigned machine hypothesis. -/
theorem stream_machine {M : BitMachine.Machine} {C : ℕ} (h : M.Fast C) :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      let L := Nat.clog 2 (n+1)
      let K := 2^(A*(k*Nat.clog 2 (k+1)))
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        Returns (BitStream.fast (M.product C) (tripleInput μ ν ξ)) [kronecker μ ν ξ]
          (K*L*(Nat.clog 2 (L+1))^2) := by
  obtain ⟨A,hA⟩ := stream_algorithm (M.rate C + 4)
  exact ⟨A, fun k n hk hn => (hA k n hk hn).2.1 _ h.contract⟩

/-- The explicit shift-and-add program gives a quadratic bound on
the same balanced tree without a machine hypothesis. -/
theorem stream_schoolbook :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      let L := Nat.clog 2 (n+1)
      let K := 2^(A*(k*Nat.clog 2 (k+1)))
      ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        Returns (BitStream.fast schoolbook (tripleInput μ ν ξ)) [kronecker μ ν ξ]
          (K*L^2) := by
  obtain ⟨A,hA⟩ := binary_schoolbook_algorithm
  have hr : BitModel.RankBound (fun k => 2^(A*(k*bits k))) := ⟨A, fun _ _ => le_rfl⟩
  obtain ⟨B,hB⟩ := rate_rank hr
  refine ⟨B, fun k n hk hn μ ν ξ hm hu hx => ?_⟩
  have hv := (hA k n hk hn μ ν ξ hm hu hx _ _ _ (Input.represents_raw _)
    (Input.represents_raw _) (Input.represents_raw _)).2
  refine ⟨stream_fast schoolbook_contract μ ν ξ hn,
    written_run (Binary.fast schoolbook) (Input.raw (axis μ)) (Input.raw (axis ν))
      (Input.raw (axis ξ)), ?_⟩
  rw [← bits_eq_clog hk, ← bits_eq_clog hn] at hv ⊢
  exact (run_bound (Binary.fast schoolbook) (stream_fits hm) (stream_fits hu) (stream_fits hx)
    (digits_le (Binary.product schoolbook) _ _ _) hv (Nat.le_self_pow (by decide) _)).trans
      (Nat.mul_le_mul_right _ (hB k hk))

/-- **Corollary 1.5** for an input and output consisting of one binary
string each. The lower bound concerns a rank-two square of a character.
Even the digits before the overhead of the encoding give the order nL. -/
theorem stream_list_optimal {k : ℕ} (hk : 2 ≤ k) :
    ∃ D : ℕ, ∀ n : ℕ, 28 ≤ n →
      let L := Nat.clog 2 (n+1)
      (∃ μ : n.Partition, rank μ = 2 ∧
        n*L ≤ 4 * (BitStream.hooks (pairInput μ μ)).1.length) ∧
      (∀ μ ν : n.Partition, rank μ ≤ k → rank ν ≤ k →
        Returns (BitStream.hooks (pairInput μ ν)) (hookAnswers μ ν) (D*n*L)) := by
  obtain ⟨A,hA⟩ := stream_algorithm 0
  obtain ⟨_,hB⟩ := binary_list_optimal hk
  refine ⟨2^(A*(k*Nat.clog 2 (k+1))), fun n hn =>
    ⟨?_,(hA k n (by omega) (by omega)).2.2⟩⟩
  obtain ⟨μ,hm,h⟩ := (hB n hn).1
  have hb := h _ (Input.represents_raw _)
  refine ⟨μ,hm,?_⟩
  change _ ≤ 4 * (BitStream.hooks (two (Input.raw (axis μ)) (Input.raw (axis μ)))).1.length
  rw [hooks_two]
  dsimp only
  rw [(write_spec _).1]
  omega

end HookLean.Young
