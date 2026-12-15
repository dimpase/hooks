import HookLean.BinaryLimits

/-!
# A single bit string for the inputs and outputs

A digit b has code 0b. The marker 10 starts a new word and 11 ends
a list of words. Thus even an empty word is distinguishable from the
end of the list. An input partition uses alternating arm and leg words.
Concatenating two or three such strings needs no rank, length or
external delimiter. Every output is a list, possibly of length one.

The writer prepends to a supplied suffix. The scanner stops at the
first end marker and leaves the suffix for the next call. Each
two-bit token costs eight operations for reading, branching, writing
and advancing. Grouping two words into a coordinate costs four more.
-/

namespace HookLean.BitStream
open Packed.Bits

/-- Insert digits before a suffix, once through the word. -/
def put : Tape → Tape → Tape × Nat
  | [], t => (t,0)
  | b::bs, t =>
    let u := put bs t
    (false::b::u.1, 8+u.2)

/-- Emit an entire list of words. The base case writes its terminator. -/
def write : List Tape → Tape × Nat
  | [] => ([true,true],8)
  | w::ws =>
    let t := write ws
    let u := put w t.1
    (true::false::u.1, 8+u.2+t.2)

def code (ws : List Tape) := (write ws).1

theorem put_spec (bs t : Tape) :
    (put bs t).1.length = 2*bs.length + t.length ∧ (put bs t).2 = 8*bs.length := by
  induction bs with
  | nil => simp [put]
  | cons b bs ih =>
    simp only [put, List.length_cons]
    omega

theorem write_spec (ws : List Tape) :
    (code ws).length = 2*(Binary.outputSize ws + ws.length + 1) ∧
    (write ws).2 = 4*(code ws).length := by
  unfold code
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have h := put_spec w (write ws).1
    have e : Binary.outputSize (w::ws) = w.length + Binary.outputSize ws := rfl
    simp only [write, List.length_cons, e]
    omega

structure Scan where
  current : Tape
  words : List Tape
  rest : Tape
  cost : Nat

/-- On valid input the first token is either a word marker or a
terminator. The current field holds digits up to the next marker. -/
def scan : Tape → Scan
  | false::b::ts =>
    let s := scan ts
    ⟨b::s.current,s.words,s.rest,8+s.cost⟩
  | true::false::ts =>
    let s := scan ts
    ⟨[],s.current::s.words,s.rest,8+s.cost⟩
  | true::true::ts => ⟨[],[],ts,8⟩
  | _ => ⟨[],[],[],8⟩

private theorem scan_put (bs t r : Tape) :
    scan ((put bs t).1 ++ r) =
      let s := scan (t ++ r)
      ⟨bs ++ s.current,s.words,s.rest,(put bs t).2 + s.cost⟩ := by
  induction bs with
  | nil => simp [put]
  | cons b bs ih =>
    simp only [put, List.cons_append, scan, ih, Nat.add_assoc]

/-- The suffix may be any string, including another complete input. -/
theorem scan_write (ws : List Tape) (r : Tape) :
    scan (code ws ++ r) = ⟨[],ws,r,(write ws).2⟩ := by
  unfold code
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [write, List.cons_append, scan, scan_put, ih, List.append_nil, Nat.add_assoc]

theorem read_code (ws : List Tape) : (scan (code ws)).words = ws := by
  have h := scan_write ws []
  rw [List.append_nil] at h
  rw [h]

theorem code_injective {as bs : List Tape} (h : code as = code bs) : as = bs := by
  rw [← read_code as, ← read_code bs, h]

def flatten : Axis → List Tape
  | [] => []
  | (p,q)::xs => p::q::flatten xs

def group : List Tape → Axis × Nat
  | p::q::ws =>
    let x := group ws
    ((p,q)::x.1,4+x.2)
  | _ => ([],0)

theorem group_flatten (xs : Axis) :
    group (flatten xs) = (xs,4*xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flatten, group, ih, List.length_cons, Nat.mul_succ, Nat.add_comm 4]

/-- Interleaved arms and legs with one list terminator. -/
def partition (xs : Axis) := code (flatten xs)

theorem partition_length (xs : Axis) :
    (partition xs).length = 2*(Binary.inputSize xs+1) := by
  have h : Binary.outputSize (flatten xs) + (flatten xs).length = Binary.inputSize xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change x.1.length + (x.2.length + Binary.outputSize (flatten xs)) +
        ((flatten xs).length+1+1) = x.1.length+x.2.length+2+Binary.inputSize xs
      omega
  rw [partition, (write_spec _).1, h]

def readPartition (t : Tape) : Axis × Tape × Nat :=
  let s := scan t
  let x := group s.words
  (x.1,s.rest,s.cost+x.2)

def price (x : Axis) := 4*(partition x).length + 4*x.length

theorem read_partition (x : Axis) (r : Tape) :
    readPartition (partition x ++ r) = (x,r,price x) := by
  simp only [readPartition, partition, scan_write, group_flatten, price, (write_spec _).2]

theorem price_le {x : Axis} {a : Paired.Axis} {k n : Nat}
    (hx : Input.Represents x a) (ha : Paired.size a ≤ n) (hd : a.length ≤ k) :
    price x ≤ (36*k+8)*TreeWork.bits n := by
  have hi := Nat.le_trans (Binary.input_le hx ha) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hd))
  have h : 0 < TreeWork.bits n := Nat.succ_pos _
  have hp := Nat.le_mul_of_pos_right k h
  rw [price,partition_length,Binary.lengths hx,Nat.add_mul, Nat.mul_assoc 36]
  rw [Nat.mul_assoc 4 k] at hi
  omega

end HookLean.BitStream
