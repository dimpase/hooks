import HookLean.PackedBits
import HookLean.TreeWork

/-!
# Unpadded input tapes for Frobenius coordinates

Tapes are unsigned and little-endian. The relation `Word` accepts the
empty tape and the single zero bit for zero. Every positive number must
use exactly its usual digits. The functions `decode` and `raw` below
describe the input convention. The normalization algorithm only handles
bits and end markers.
-/

namespace HookLean.Input
open Packed.Bits TreeWork

def decode : Tape → Nat
  | [] => 0
  | b::bs => b.toNat + 2*decode bs

theorem decode_step (xs : Tape) :
    decode xs = (xs.headD false).toNat + 2*decode xs.tail := by
  cases xs <;> rfl

theorem decode_bound (xs : Tape) : decode xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [decode, List.length_cons, Nat.pow_succ]
    cases x <;> simp [Bool.toNat] <;> omega

theorem decode_encode {L n : Nat} (h : n < 2^L) : decode (encode L n) = n := by
  induction L generalizing n with
  | zero => rw [Nat.pow_zero] at h; rw [encode, decode]; omega
  | succ L ih =>
    rw [Nat.pow_succ] at h
    rw [encode, decode, ih (by omega), Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
    omega

theorem decode_low (xs : Tape) : (decode xs).testBit 0 = xs.headD false := by
  rw [Nat.testBit_zero, decode_step]
  cases xs.headD false <;> simp [Bool.toNat]

theorem decode_half (xs : Tape) : decode xs / 2 = decode xs.tail := by
  rw [decode_step]
  cases xs.headD false <;> simp [Bool.toNat] <;> omega

theorem encode_decode (xs : Tape) : encode xs.length (decode xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, encode, decode_low, decode_half]
    exact congrArg (x :: ·) ih

theorem lt_capacity (n : Nat) : n < 2^bits n := by
  by_cases hn : n = 0
  · subst n
    decide
  exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)

theorem bits_mono {x y : Nat} (h : x ≤ y) : bits x ≤ bits y := by
  by_cases hx : x = 0
  · simp [hx, bits]
  exact (Nat.log2_lt hx).mpr (Nat.lt_of_le_of_lt h (lt_capacity y))

theorem decode_bits (n : Nat) : decode (encode (bits n) n) = n :=
  decode_encode (lt_capacity _)

/-- No redundant high bits. -/
structure Word (xs : Tape) (n : Nat) : Prop where
  value : decode xs = n
  length_le : xs.length ≤ bits n

theorem Word.width {xs : Tape} {n : Nat} (h : Word xs n) (hne : xs ≠ []) :
    xs.length = bits n := by
  have hl := h.length_le
  by_cases hn : n = 0
  · subst n
    have : bits 0 = 1 := rfl
    have hp : xs.length ≠ 0 := fun e => hne (List.eq_nil_of_length_eq_zero e)
    omega
  have hp := decode_bound xs
  rw [h.value] at hp
  exact Nat.le_antisymm hl ((Nat.log2_lt hn).mpr hp)

theorem Word.canonical {xs : Tape} {n : Nat} (h : Word xs n) (hne : xs ≠ []) :
    xs = encode (bits n) n := by
  rw [← h.width hne, ← h.value, encode_decode]

theorem word_encode (n : Nat) : Word (encode (bits n) n) n :=
  ⟨decode_bits _, Nat.le_of_eq (encode_length ..)⟩

theorem word_iff (xs : Tape) (n : Nat) :
    Word xs n ↔ xs = encode (bits n) n ∨ (xs = [] ∧ n = 0) := by
  constructor
  · intro h
    by_cases he : xs = []
    · subst xs
      exact Or.inr ⟨rfl,h.value.symm⟩
    exact Or.inl (h.canonical he)
  · rintro (rfl | ⟨rfl,rfl⟩)
    · exact word_encode _
    · exact ⟨rfl,Nat.zero_le _⟩

/-- An axis may independently choose either permitted encoding of
zero at each coordinate. -/
inductive Represents : Axis → Paired.Axis → Prop
  | nil : Represents [] []
  | cons {p q : Tape} {x y : Nat} {ps : Axis} {xs : Paired.Axis}
      (hp : Word p x) (hq : Word q y) (hs : Represents ps xs) :
      Represents ((p,q)::ps) ((x,y)::xs)

/-- The usual representation with one bit for zero. -/
def raw (a : Paired.Axis) : Axis :=
  a.map fun x => (encode (bits x.1) x.1, encode (bits x.2) x.2)

theorem represents_raw (a : Paired.Axis) : Represents (raw a) a := by
  induction a with
  | nil => exact .nil
  | cons x xs ih => exact .cons (word_encode _) (word_encode _) ih

end HookLean.Input
