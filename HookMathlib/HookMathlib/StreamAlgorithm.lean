import HookLean.StreamPrograms
import HookMathlib.MachineAlgorithm

/-!
# Theorem 1.1 with a single binary string in each direction

The input is made from the ordinary Frobenius coordinates of the
partitions. No size, bit width, rank, word boundary or partition
boundary is supplied to the program separately. The output contains
the canonical binary answers in order with their delimiters.
-/

noncomputable section
namespace HookLean.Young
open BitStream Packed.Bits TreeWork YoungDiagram

variable {k n : ℕ} {μ ν ξ : Nat.Partition n}

/-- The arm and leg of each diagonal box, in order from the top left. -/
def encoded (μ : Nat.Partition n) : Tape := partition (Input.raw (axis μ))

/-- A single pass recovers this diagram's coordinates and the
unconsumed part of the input. -/
theorem read_encoded (μ : Nat.Partition n) (r : Tape) :
    let v := readPartition (encoded μ ++ r)
    Input.decodeAxis v.1 = axis μ ∧ v.2.1 = r := by
  simp only [encoded, read_partition]
  constructor
  · simp [Input.raw,Input.decodeAxis,List.map_map,Function.comp_def,Input.decode_bits]
  · trivial

/-- Even when the sizes are not supplied, the first partition and
the start of the following input are uniquely determined. -/
theorem encoded_prefix {m : ℕ} {ρ : Nat.Partition m} {s t : Tape}
    (h : encoded μ ++ s = encoded ρ ++ t) :
    (⟨n,μ⟩ : Σ i, Nat.Partition i) = ⟨m,ρ⟩ ∧ s = t := by
  obtain ⟨he,hs⟩ := read_encoded μ s
  rw [h] at he hs
  have ha := he.symm.trans (read_encoded ρ t).1
  have hn : n = m := (size_axis μ).symm.trans ((congrArg Paired.size ha).trans (size_axis ρ))
  subst m
  have hp : μ = ρ := ofPartition_injective (frobeniusCoordinates_injective ha)
  exact ⟨by rw [hp], hs.symm.trans (read_encoded ρ t).2⟩

theorem encoded_injective : Function.Injective (@encoded n) := by
  intro μ ν h
  have he := (encoded_prefix (s := []) (t := []) (congrArg (· ++ []) h)).1
  simpa using he

theorem encoded_length (hn : 0 < n) (hμ : rank μ ≤ k) :
    let L := Nat.clog 2 (n+1)
    2*L + 2 ≤ (encoded μ).length ∧ (encoded μ).length ≤ 8*k*L + 2 := by
  have ⟨hl,hu⟩ := input_size hn hμ (Input.represents_raw _)
  dsimp only [encoded]
  rw [partition_length, Nat.mul_assoc 8]
  rw [Nat.mul_assoc 4] at hu
  omega

def pairInput (μ ν : Nat.Partition n) := encoded μ ++ encoded ν
def tripleInput (μ ν ξ : Nat.Partition n) := encoded μ ++ pairInput ν ξ

/-- Unconditional bit-string correctness, even without a rank bound. -/
theorem stream_single (μ ν ξ : Nat.Partition n) (hn : 0 < n) :
    (BitStream.single (tripleInput μ ν ξ)).1 = answers [kronecker μ ν ξ] := by
  change (BitStream.run Binary.single (three (Input.raw (axis μ))
    (Input.raw (axis ν)) (Input.raw (axis ξ)))).1 = _
  rw [run_three]
  dsimp only
  rw [binary_single hn (Input.represents_raw _) (Input.represents_raw _) (Input.represents_raw _)]
  rfl

theorem stream_fast {f : BinaryWord.Multiplier} {time : ℕ → ℕ}
    (hf : BinaryWord.Contract f time) (μ ν ξ : Nat.Partition n) (hn : 0 < n) :
    (BitStream.fast f (tripleInput μ ν ξ)).1 = answers [kronecker μ ν ξ] := by
  change (BitStream.run (Binary.fast f) (three (Input.raw (axis μ))
    (Input.raw (axis ν)) (Input.raw (axis ξ)))).1 = _
  rw [run_three]
  dsimp only
  rw [binary_fast hf hn (Input.represents_raw _) (Input.represents_raw _) (Input.represents_raw _)]
  rfl

theorem stream_hooks (μ ν : Nat.Partition n) (hn : 0 < n) :
    (BitStream.hooks (pairInput μ ν)).1 = answers (hookAnswers μ ν) := by
  change (BitStream.hooks (two (Input.raw (axis μ)) (Input.raw (axis ν)))).1 = _
  rw [hooks_two]
  dsimp only
  rw [binary_hooks hn (Input.represents_raw _) (Input.represents_raw _)]
  rfl

theorem stream_fits (hμ : rank μ ≤ k) : Fits k n (Input.raw (axis μ)) :=
  price_le (Input.represents_raw _) (size_axis μ).le (by rwa [length_axis])

/-- The bit string, its physical length and the complete charge. -/
structure Returns (v : Tape × ℕ) (out : List ℕ) (budget : ℕ) : Prop where
  correct : v.1 = answers out
  written : v.1.length ≤ v.2
  cost : v.2 ≤ budget

theorem Returns.decoded {v : Tape × ℕ} {out : List ℕ} {budget : ℕ}
    (h : Returns v out budget) : values v.1 = out := by rw [h.correct, read_answers]

/-- **Theorem 1.1 on bit strings.** All programs have the same type
`List Bool → List Bool × ℕ`. The second projection charges parsing,
the algorithm and the final serialization. Only the faster estimate
has a scalar hypothesis. -/
theorem stream_algorithm (C : ℕ) :
    ∃ A : ℕ, ∀ k n : ℕ, 0 < k → 0 < n →
      let L := Nat.clog 2 (n+1)
      let K := 2^(A*(k*Nat.clog 2 (k+1)))
      (∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        Returns (BitStream.single (tripleInput μ ν ξ)) [kronecker μ ν ξ] (K*L^2)) ∧
      (∀ f, BinaryWord.FastMultiplier f C →
        ∀ μ ν ξ : Nat.Partition n, rank μ ≤ k → rank ν ≤ k → rank ξ ≤ k →
        Returns (BitStream.fast f (tripleInput μ ν ξ)) [kronecker μ ν ξ]
          (K*L*(Nat.clog 2 (L+1))^2)) ∧
      (∀ μ ν : Nat.Partition n, rank μ ≤ k → rank ν ≤ k →
        Returns (BitStream.hooks (pairInput μ ν)) (hookAnswers μ ν) (K*n*L)) := by
  obtain ⟨A,hA⟩ := binary_algorithm C
  have hr : BitModel.RankBound (fun k => 2^(A*(k*bits k))) := ⟨A, fun _ _ => le_rfl⟩
  obtain ⟨B,hB⟩ := rate_rank hr
  refine ⟨B, fun k n hk hn => ?_⟩
  dsimp only
  rw [← bits_eq_clog hk, ← bits_eq_clog hn, ← bits_eq_clog (show 0 < bits n from Nat.succ_pos _)]
  obtain ⟨hd,hf,hl⟩ := hA k n hk hn
  have hb := hB k hk
  refine ⟨?_,?_,?_⟩
  · intro μ ν ξ hm hu hx
    have hv := (hd μ ν ξ hm hu hx _ _ _ (Input.represents_raw _) (Input.represents_raw _)
      (Input.represents_raw _)).2
    refine ⟨stream_single μ ν ξ hn, written_run Binary.single (Input.raw (axis μ))
      (Input.raw (axis ν)) (Input.raw (axis ξ)), ?_⟩
    exact (run_bound Binary.single (stream_fits hm) (stream_fits hu) (stream_fits hx)
      (digits_le Binary.direct _ _ _) hv (Nat.le_self_pow (by decide) _)).trans
        (Nat.mul_le_mul_right _ hb)
  · intro f h μ ν ξ hm hu hx
    have hv := (hf f h μ ν ξ hm hu hx _ _ _ (Input.represents_raw _) (Input.represents_raw _)
      (Input.represents_raw _)).2
    refine ⟨stream_fast h μ ν ξ hn, written_run (Binary.fast f) (Input.raw (axis μ))
      (Input.raw (axis ν)) (Input.raw (axis ξ)), ?_⟩
    rw [Nat.mul_assoc _ (bits n)]
    exact (run_bound (Binary.fast f) (stream_fits hm) (stream_fits hu) (stream_fits hx)
      (digits_le (Binary.product f) _ _ _) hv (BitModel.bits_le_treeLength n)).trans
        (Nat.mul_le_mul_right _ hb)
  · intro μ ν hm hu
    obtain ⟨he,hv⟩ := hl μ ν hm hu _ _ (Input.represents_raw _) (Input.represents_raw _)
    have hl' := congrArg List.length he
    rw [List.length_map, hookAnswers, List.length_ofFn] at hl'
    rw [Nat.mul_assoc _ n] at hv ⊢
    refine ⟨stream_hooks μ ν hn, written_hooks (Input.raw (axis μ)) (Input.raw (axis ν)), ?_⟩
    exact (hooks_bound (stream_fits hm) (stream_fits hu) hv hl' hn).trans (Nat.mul_le_mul_right _ hb)

end HookLean.Young
