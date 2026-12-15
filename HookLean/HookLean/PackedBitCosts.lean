import HookLean.FastBits

/-!
# Cost of the prepared binary implementation

The full setup charge for the compiled columns, tape scans and binary
permutation enumeration fits inside the original setup bound. A leaf
only requests one bit per row, with an index whose length is bounded
by the bit length of the number of digits.
-/

namespace HookLean.BitModel

open Paired Packed TreeWork

theorem word_ge_stream (k n : Nat) : 32 * bits n ≤ word k n := by
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (localBase_le k)
  have h := Nat.mul_pos (Nat.pow_pos (n := 2) (Nat.succ_pos (6*k)))
    (Nat.pow_pos (n := 2) (Nat.succ_pos (addressBits k)))
  exact Nat.le_mul_of_pos_right 32 (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))

theorem digit_index (j L : Nat) (h : j < L) : bits j ≤ bits L := by
  by_cases hj : j = 0
  · simp [bits, hj]
  have he : L < 2^(L.log2+1) :=
    (Nat.log2_lt (by omega : L ≠ 0)).mp (Nat.lt_succ_self _)
  exact Nat.succ_le_of_lt ((Nat.log2_lt hj).mpr (Nat.lt_trans h he))

/-- Reading a vector uses two indexed accesses per row. This part of the
pick budget suffices for both address strings and two control bits per
access, including when the first digit is also the last. -/
theorem vector_read_le (k n m : Nat) (hm : m ≤ 6*k) :
    2*m*(addressBits k + bits (bits n) + 2) ≤ leafWord k n := by
  let A := addressBits k + 1
  let B := bits (bits n)
  have ha : 0 < A := Nat.succ_pos _
  have hb : 0 < B := Nat.succ_pos _
  have hu : addressBits k + B + 2 ≤ 3*(A*B) := by
    have := Nat.le_mul_of_pos_right A hb
    have := Nat.le_mul_of_pos_left B ha
    unfold A at *
    omega
  refine Nat.le_trans (Nat.mul_le_mul_left (2*m) hu) ?_
  rw [← Nat.mul_assoc (2*m), ← Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (base_le_leafBase k)
  apply Nat.le_trans _ (localBase_le k)
  have h₁ := Nat.le_mul_of_pos_left (6*k+1) (Nat.succ_pos (6*k))
  have h₂ := Nat.le_mul_of_pos_left A ha
  have h₃ : m*A ≤ (6*k+1)^2 * A^2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans (Nat.le_succ_of_le hm) h₁) h₂
  rw [Nat.mul_right_comm 2 m 3, Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide : 2*3 ≤ 32) (Nat.le_trans h₃ (Nat.le_add_right _ _))

/-- Both of the indexed accesses are in bounds for every digit. The
index bounds justify using the preceding vector budget. -/
theorem prepared_index {k n : Nat} (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (i : Fin (2*(a.length+b.length+c.length))) (j : Nat) (hj : j < bits n) :
    let T := Bits.prepare (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c)
    i.val < T.1.size ∧ j < (T.1[i.val]?.getD #[]).size ∧
    bits i.val ≤ addressBits k ∧ bits j ≤ bits (bits n) := by
  simp only [Bits.prepare_eq, Bits.pack, Array.size_ofFn, Array.getElem?_ofFn,
    dite_eq_left i.isLt, Option.getD_some, List.size_toArray, Bits.encode_length]
  refine ⟨i.isLt, hj, ?_, digit_index _ _ hj⟩
  have := Nat.log2_le_self i.val
  unfold addressBits bits
  omega

/-- Run directly on the little-endian binary tapes, using the actual
cost of preparing the column tables and target bits. -/
def fastBinary (product : Routine) (k : Nat) (hk : 0 < k)
    (a b c : Bits.Axis) (n : Nat) : Int × Nat :=
  solveWith (uniform (leafWord k n)) (uniform (word k n)) product k hk a b c n (word k n)

/-- Any product routine satisfying the local refinement property yields
the same answer and obeys the previous global charged bound. -/
theorem fastBinary_refines (product : Routine) (mulPrice : Nat → Nat)
    (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat)
    (hp : ProductRefines product (internal mulPrice k) (bits n)) :
    let x := fastBinary product k hk (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n
    let y := fast mulPrice k hk a b c n
    x.1 = y.1 ∧ x.2 ≤ y.2 := by
  have h := solveWith_refines (uniform (leafWord k n)) (uniform (word k n))
    product _ k hk a b c n (word k n) hp
  exact ⟨h.1.trans (solveBits_result ..),
    Nat.le_trans h.2 (solveBits_le _ _ _ k hk a b c n _ (word_ge_stream k n))⟩

end HookLean.BitModel
