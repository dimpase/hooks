import HookLean.BinaryWord
import HookLean.InputWord

/-!
# Canonical unsigned output from fixed-width words

A backwards pass drops high zero bits. Once the first one has been
retained, all remaining bits are copied, including low zero bits.
The empty result is replaced by the single zero bit. All operations
inspect only bits and end markers. The same routine works for the
single coefficient and for the complete list in leg order.
-/

namespace HookLean.Output
open Packed.Bits TreeWork

/-- Reinsert a low bit unless the entire suffix, including it, is zero. -/
private def prepend : Bool → Tape → Tape
  | false, [] => []
  | x, xs => x :: xs

/-- The terminal test costs one unit. The per-bit budget includes
the end test, the read and write, a stack push and pop for the reverse
scan, the two keep tests, and the movements of the heads. -/
private def trim : Tape → Tape × Nat
  | [] => ([],1)
  | b::bs =>
    let r := trim bs
    (prepend b r.1, r.2+12)

/-- Restore one zero bit if the entire input was zero. -/
def format (w : BinaryWord.Word) : Tape × Nat :=
  let r := trim w
  (if r.1.isEmpty then [false] else r.1, r.2+3)

/-- Four additional units per word allow reading the list structure
and delimiting consecutive outputs. -/
def formatList : List BinaryWord.Word → List Tape × Nat
  | [] => ([],1)
  | w::ws =>
    let r := format w
    let t := formatList ws
    (r.1::t.1, r.2+t.2+4)

def factor : Nat := 16

private theorem prepend_value (x : Bool) (xs : Tape) :
    Input.decode (prepend x xs) = x.toNat + 2 * Input.decode xs := by
  cases x <;> cases xs <;> rfl

private theorem trim_value (w : Tape) : Input.decode (trim w).1 = Input.decode w := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [trim, prepend_value, ih, Input.decode]

private theorem trim_width (w : Tape) {L : Nat} (h : Input.decode w < 2^L) :
    (trim w).1.length ≤ L := by
  induction w generalizing L with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [Input.decode] at h
    cases L with
    | zero =>
      rw [Nat.pow_zero] at h
      have he : x = false := by cases x <;> simp at * <;> omega
      have ht := ih (L := 0) (by rw [Nat.pow_zero]; omega)
      simp only [trim, he, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ht)]
      exact Nat.le_refl _
    | succ L =>
      rw [Nat.pow_succ] at h
      have ht := ih (L := L) (by omega)
      have aux (b : Bool) (t : Tape) : (prepend b t).length ≤ t.length+1 := by
        cases b <;> cases t <;> simp [prepend]
      exact Nat.le_trans (aux _ _) (Nat.succ_le_succ ht)

theorem format_value (w : BinaryWord.Word) :
    (format w).1 = encode (bits (Input.decode w)) (Input.decode w) := by
  have hv := trim_value w
  have hl := trim_width w (Input.lt_capacity _)
  rw [format]
  dsimp only
  split
  next h =>
    rw [List.isEmpty_iff.mp h] at hv
    rw [← hv]
    rfl
  next h =>
    exact Input.Word.canonical ⟨hv, hl⟩ (fun he => h (List.isEmpty_iff.mpr he))

theorem format_charge (w : BinaryWord.Word) : (format w).2 = 12*w.length+4 := by
  have h : (trim w).2 = 12*w.length+1 := by
    induction w with
    | nil => rfl
    | cons x xs ih => simp only [trim, ih, List.length_cons, Nat.mul_succ]
  simp only [format, h]

/-- The low bits of a nonnegative integer and its natural-number
encoding coincide, even before a separate sign bit is reserved. -/
theorem encode_nat (s x : Nat) : BinaryWord.encode s (x : Int) = encode s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    have h : BinaryWord.low (x : Int) = x.testBit 0 := by
      rw [BinaryWord.low, Nat.testBit_zero]
      by_cases he : x%2 = 1 <;> simp [he] <;> omega
    rw [BinaryWord.encode, encode, h]
    have e : (x : Int) / 2 = ((x/2 : Nat) : Int) := by omega
    rw [e, ih]

theorem format_correct (s x : Nat) (hx : bits x ≤ s) :
    (format (BinaryWord.encode s (x : Int))).1 = encode (bits x) x ∧
    (format (BinaryWord.encode s (x : Int))).2 ≤ factor * (s+1) := by
  rw [format_value, format_charge, BinaryWord.length_encode, encode_nat,
    Input.decode_encode (Nat.lt_of_lt_of_le (Input.lt_capacity x)
      (Nat.pow_le_pow_right (by decide) hx)), factor]
  exact ⟨rfl, by omega⟩

theorem formatList_charge (s : Nat) (xs : List Nat) :
    (formatList (xs.map fun x : Nat => BinaryWord.encode s (x : Int))).2 =
      xs.length * (12*s+8)+1 := by
  induction xs with
  | nil => simp [formatList]
  | cons x xs ih =>
    simp only [List.map_cons, formatList, format_charge, BinaryWord.length_encode,
      ih, List.length_cons, Nat.succ_mul xs.length]
    omega

theorem formatList_correct (s : Nat) (xs : List Nat) (h : ∀ x ∈ xs, bits x ≤ s) :
    (formatList (xs.map fun x : Nat => BinaryWord.encode s (x : Int))).1 =
      xs.map (fun x => encode (bits x) x) ∧
    (formatList (xs.map fun x : Nat => BinaryWord.encode s (x : Int))).2 ≤
      (xs.length+1)*factor*(s+1) := by
  constructor
  · induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, formatList, (format_correct s x (h x (by simp))).1,
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  · rw [formatList_charge, Nat.mul_assoc, Nat.succ_mul xs.length, factor]
    have := Nat.mul_le_mul_left xs.length (show 12*s+8 ≤ 16*(s+1) by omega)
    omega

end HookLean.Output
