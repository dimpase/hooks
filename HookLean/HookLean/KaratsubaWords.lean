import HookLean.UnsignedProduct
import HookLean.InputSize

/-!
# Bit operations for Karatsuba multiplication

At a split of two 2m-bit inputs, each recursive operand has m+1 bits.
In particular the sum of two halves is formed without losing the carry.
The integer expressions in the statements specify values. The operations
themselves use scans, padding, shifts and the fixed-width adder.
-/

namespace HookLean.BinaryWord.Karatsuba

/-- Unsigned value and physical length. -/
structure Holds (w : Word) (s x : Nat) : Prop where
  length : w.length = s
  value : Input.decode w = x

variable {a b : Word} {s x y m : Nat}

theorem Holds.lt (h : Holds a s x) : x < 2^s := by
  rw [← h.length, ← h.value]
  exact Input.decode_bound _

theorem holds_encode (h : x < 2^s) : Holds (encode s x) s x := by
  refine ⟨length_encode _ _, ?_⟩
  rw [Output.encode_nat, Input.decode_encode h]

theorem product_lt (hx : Holds a s x) (hy : Holds b s y) : x*y < 2^(2*s) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt hx.lt hy.lt

def resize (s : Nat) (w : Word) := (Input.pad (List.replicate s false) w).1

theorem resize_eq (w : Word) (s : Nat) : resize s w = encode s (Input.decode w) := by
  rw [resize, Input.pad_spec, List.length_replicate, Output.encode_nat]

theorem Holds.resize (h : Holds a s x) (t : Nat) (hs : s ≤ t) :
    Holds (Karatsuba.resize t a) t x := by
  rw [resize_eq, h.value]
  exact holds_encode (Nat.lt_of_lt_of_le h.lt (Nat.pow_le_pow_right (by decide) hs))

theorem decode_append (u v : Word) :
    Input.decode (u ++ v) = Input.decode u + 2^u.length * Input.decode v := by
  induction u with
  | nil => simp [Input.decode]
  | cons b bs ih =>
    simp only [List.cons_append, Input.decode, List.length_cons, Nat.pow_succ, ih]
    grind

def shift (s d : Nat) (w : Word) := (List.replicate d false ++ w).take s

theorem shift_eq (s d : Nat) (x : Int) :
    shift s d (encode s x) = encode s ((2:Int)^d*x) := by
  have h : List.replicate d false ++ encode s x = encode (s+d) ((2:Int)^d*x) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [List.replicate_succ, List.cons_append, ih, Nat.add_succ, Int.pow_succ,
        Int.mul_comm _ 2, Int.mul_assoc, shift_encode]
  rw [shift, h, take_encode _ _ _ (Nat.le_add_right _ _)]

structure Parts where
  lo : Word
  hi : Word
  sum : Word

/-- Two scans split the input. The allowance includes generating
padding clocks, reading the halves, appending zeros and copying the
three inputs for the recursive calls. The addition is charged separately. -/
def split (m : Nat) (w : Word) : Parts × Nat :=
  let u := resize (m+1) (w.take m)
  let v := resize (m+1) (w.drop m)
  let z := add u v
  (⟨u,v,z.1⟩, z.2 + 80*(m+1))

theorem split_spec (h : Holds a (2*m) x) :
    ∃ u v : Nat, x = u + 2^m*v ∧
      Holds (split m a).1.lo (m+1) u ∧ Holds (split m a).1.hi (m+1) v ∧
      Holds (split m a).1.sum (m+1) (u+v) ∧ (split m a).2 = 90*(m+1) := by
  have h₀ : (a.take m).length = m := by rw [List.length_take, h.length]; omega
  have h₁ : (a.drop m).length = m := by rw [List.length_drop, h.length]; omega
  have hu : Holds (a.take m) m (Input.decode (a.take m)) := ⟨h₀,rfl⟩
  have hv : Holds (a.drop m) m (Input.decode (a.drop m)) := ⟨h₁,rfl⟩
  refine ⟨_,_,?_, hu.resize (m+1) (by omega), hv.resize (m+1) (by omega), ?_, ?_⟩
  · have hw := decode_append (a.take m) (a.drop m)
    rw [List.take_append_drop, h.value, h₀] at hw
    exact hw
  · simp only [split, resize_eq, add_encode, ← Int.natCast_add]
    apply holds_encode
    have := hu.lt
    have := hv.lt
    rw [Nat.pow_succ]
    omega
  · simp only [split, resize_eq, add_encode]
    omega

end HookLean.BinaryWord.Karatsuba
