import HookLean.TreeWork

/-!
# Fixed-width binary words

The first bit has weight 1. The highest bit of a nonempty word has
negative weight. Encoding at a shorter width keeps the low bits. The
arithmetic uses only bits, with integers serving to specify their values.
-/

namespace HookLean.BinaryWord
open TreeWork

abbrev Word := List Bool

/-- The low bit, also for negative arguments. -/
def low (x : Int) : Bool := x % 2 == 1

theorem low_toInt (x : Int) : (low x).toInt = x % 2 := by
  by_cases h : x % 2 = 1
  · simp [low,h]
  · simp [low, show x % 2 = 0 by omega]

def encode : Nat → Int → Word
  | 0, _ => []
  | s+1, x => low x :: encode s (x / 2)

@[simp] theorem length_encode (s : Nat) (x : Int) : (encode s x).length = s := by
  induction s generalizing x <;> simp [encode, *]

theorem encode_zero (s : Nat) : encode s 0 = List.replicate s false := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [encode, List.replicate_succ]
    exact congrArg (false :: ·) ih

theorem encode_neg_one (s : Nat) : encode s (-1) = List.replicate s true := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [encode, List.replicate_succ]
    exact congrArg (true :: ·) ih

def decode : Word → Int
  | [] => 0
  | [b] => -b.toInt
  | b::c::cs => b.toInt + 2 * decode (c::cs)

/-- Appending copies of the sign bit preserves the signed value. -/
def extend (extra : Nat) : Word → Word
  | [] => List.replicate extra false
  | [b] => b :: List.replicate extra b
  | b::c::cs => b :: extend extra (c::cs)

def Fits (s : Nat) (x : Int) := -((2^s : Nat) : Int) ≤ x ∧ x < ((2^s : Nat) : Int)

theorem fits_half {s : Nat} {x : Int} (h : Fits (s+1) x) : Fits s (x/2) := by
  unfold Fits at *
  rw [Nat.pow_succ] at h
  omega

theorem fits_of_width {s : Nat} {x : Int} (h : bits x.natAbs + 1 ≤ s+1) : Fits s x := by
  have he : x.natAbs < 2^s := by
    by_cases hx : x.natAbs = 0
    · rw [hx]
      exact Nat.two_pow_pos _
    exact (Nat.log2_lt hx).mp (by unfold bits at h; omega)
  unfold Fits
  omega

theorem decode_fits {s : Nat} {x : Int} (h : Fits s x) : decode (encode (s+1) x) = x := by
  induction s generalizing x with
  | zero =>
    have : x = 0 ∨ x = -1 := by unfold Fits at h; simp at h; omega
    rcases this with rfl | rfl <;> decide
  | succ s ih =>
    have he := ih (fits_half h)
    rw [encode] at he
    rw [encode,encode,decode,he,low_toInt,Int.emod_add_mul_ediv]

theorem decode_encode {s : Nat} {x : Int} (h : bits x.natAbs + 1 ≤ s) :
    decode (encode s x) = x := by
  cases s with
  | zero => omega
  | succ s => exact decode_fits (fits_of_width h)

theorem extend_fits {s : Nat} {x : Int} (h : Fits s x) (d : Nat) :
    extend d (encode (s+1) x) = encode (s+1+d) x := by
  induction s generalizing x with
  | zero =>
    have : x = 0 ∨ x = -1 := by unfold Fits at h; simp at h; omega
    rw [Nat.add_comm 1 d]
    rcases this with rfl | rfl
    · rw [encode_zero, encode_zero, List.replicate_succ]
      rfl
    · rw [encode_neg_one, encode_neg_one, List.replicate_succ]
      rfl
  | succ s ih =>
    have he := ih (fits_half h)
    rw [encode] at he
    rw [Nat.succ_add,encode,encode,extend,he]
    rw [Nat.succ_add (s+1) d, encode]

theorem extend_encode {s : Nat} {x : Int} (h : bits x.natAbs + 1 ≤ s) (d : Nat) :
    extend d (encode s x) = encode (s+d) x := by
  cases s with
  | zero => omega
  | succ s => exact extend_fits (fits_of_width h) d

end HookLean.BinaryWord
