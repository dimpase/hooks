import HookLean.PlanWork

/-!
# Binary input and one-pass target preparation

Input tapes contain bits in increasing order of significance, padded to
the common input width. `encode` describes the relation between such a
tape and the natural number it represents. The algorithm starts with
tapes. It never converts a natural number to bits inside a column scan.

The adder uses two XOR gates, two AND gates and one OR gate. Its cost is
measured in single-bit gates, sequential tape reads and writes, and end
markers. Packing an output tape into an indexed row charges a second
pass for both reading and writing each bit. Scanning these tapes does
not require random access.
-/

namespace HookLean.Packed.Bits

abbrev Tape := List Bool
abbrev Axis := List (Tape × Tape)
abbrev Buffer := Array (Array Bool)

/-- Padded, little-endian representation of the low `L` bits. -/
def encode : Nat → Nat → Tape
  | 0, _ => []
  | L+1, x => x.testBit 0 :: encode L (x / 2)

@[simp] theorem encode_length (L x : Nat) : (encode L x).length = L := by
  induction L generalizing x <;> simp [encode, *]

theorem encode_index (L x j : Nat) (hj : j < L) :
    (encode L x)[j]? = some (x.testBit j) := by
  induction L generalizing x j with
  | zero => omega
  | succ L ih =>
    cases j with
    | zero => rfl
    | succ j => rw [encode, List.getElem?_cons_succ, Nat.testBit_succ, ih _ _ (by omega)]

def encodePair (L : Nat) (x : Nat × Nat) : Tape × Tape := (encode L x.1, encode L x.2)

def encodeAxis (L : Nat) (a : Paired.Axis) : Axis := a.map (encodePair L)

@[simp] theorem encodeAxis_length (L : Nat) (a : Paired.Axis) :
    (encodeAxis L a).length = a.length := List.length_map _

theorem encodeAxis_append (L : Nat) (a b : Paired.Axis) :
    encodeAxis L a ++ encodeAxis L b = encodeAxis L (a ++ b) :=
  List.map_append.symm

/-- Sum bit and outgoing carry. -/
def fullAdder (x y carry : Bool) : Bool × Bool :=
  let s := x ^^ y
  (s ^^ carry, (x && y) || (s && carry))

theorem fullAdder_spec (x y : Nat) (c : Bool) :
    let z := fullAdder (x.testBit 0) (y.testBit 0) c
    z.1 = (x+y+c.toNat).testBit 0 ∧
    (x+y+c.toNat)/2 = x/2 + y/2 + z.2.toNat := by
  simp only [Nat.testBit_zero]
  by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;> cases c <;>
    simp [fullAdder, hx, hy] <;> omega

/-- Stream the sum of two equally long inputs and an initial carry,
discarding overflow. The charge for a digit includes the five gates,
two reads, one write and two end tests. -/
def add : Tape → Tape → Bool → Tape × Nat
  | x::xs, y::ys, c =>
    let z := fullAdder x y c
    let t := add xs ys z.2
    (z.1::t.1, t.2 + 10)
  | _, _, _ => ([],2)

theorem add_encode (L x y : Nat) (c : Bool) :
    add (encode L x) (encode L y) c = (encode L (x+y+c.toNat), 10*L + 2) := by
  induction L generalizing x y c with
  | zero => rfl
  | succ L ih =>
    obtain ⟨hs,hc⟩ := fullAdder_spec x y c
    rw [encode, encode, add, encode]
    simp only [ih, hs, hc, Nat.mul_succ]

/-- Interleaved row pairs. The first row of each pair is the low bits
of `arm + leg + 1` and the second row is a copy of the leg. -/
def rows : Axis → List (Array Bool) × Nat
  | [] => ([],1)
  | (x,y)::rest =>
    let z := add x y true
    let r := rows rest
    (z.1.toArray :: y.toArray :: r.1, r.2 + z.2 + 2*(z.1.length+y.length) + 4)

theorem rows_size (a : Axis) : (rows a).1.length = 2*a.length := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [rows, ih]; omega

theorem rows_charge (L : Nat) (a : Paired.Axis) :
    (rows (encodeAxis L a)).2 = a.length * (14*L + 6) + 1 := by
  induction a with
  | nil => simp [encodeAxis, rows]
  | cons x xs ih =>
    change (rows (encodePair L x :: encodeAxis L xs)).2 = _
    simp only [encodePair, rows, add_encode, encode_length, ih, List.length_cons, Nat.succ_mul]
    omega

def target (a : Paired.Axis) (i : Nat) :=
  let x := a.getD (i/2) (0,0)
  if i%2 = 0 then x.1 + x.2 + 1 else x.2

theorem rows_index (L : Nat) (a : Paired.Axis) (i : Nat) (hi : i < 2*a.length) :
    (rows (encodeAxis L a)).1[i]? = some (encode L (target a i)).toArray := by
  induction a generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    change (rows (encodePair L x :: encodeAxis L xs)).1[i]? = _
    simp only [encodePair, rows, add_encode]
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ, ih i (by
          rw [List.length_cons] at hi; omega)]
        simp only [target, Nat.add_mod_right i 2, Nat.add_div_right i (show 0 < 2 by decide),
          List.getD_cons_succ]

/-- Construct the indexed output buffer, charging the concatenation of
the three input lists and the transfer of the row references. -/
def prepare (a b c : Axis) : Buffer × Nat :=
  let r := rows (a ++ b ++ c)
  (r.1.toArray, r.2 + 2*(a.length+b.length+c.length) + 2*r.1.length + 1)

theorem prepare_charge (L : Nat) (a b c : Paired.Axis) :
    (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).2 =
      (a.length+b.length+c.length) * (14*L + 12) + 2 := by
  simp only [prepare, encodeAxis_append, rows_charge, rows_size, encodeAxis_length,
    List.length_append]
  rw [show 14*L+12 = 14*L+6+6 from by omega, Nat.mul_add _ (14*L+6) 6]
  omega

variable {m : Nat}

/-- The specification of a prepared target buffer for a general vector. -/
def pack (b : Carry.Vec m) (L : Nat) : Buffer :=
  Array.ofFn fun i => (encode L (b i)).toArray

theorem prepare_eq (L : Nat) (a b c : Paired.Axis) :
    (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).1 =
      pack (Paired.rhs a b c) L := by
  simp only [prepare, encodeAxis_append]
  apply Array.ext_getElem?
  intro i
  rw [List.getElem?_toArray, pack, Array.getElem?_ofFn]
  split
  next h => exact rows_index L (a++b++c) i (by simpa only [List.length_append] using h)
  next h =>
    apply List.getElem?_eq_none
    simp only [rows_size, encodeAxis_length, List.length_append]
    omega

/-- Reading the target uses two indexed accesses and a Boolean conversion.
It involves no operation on an input-length integer. -/
def read (t : Buffer) (j : Nat) : Carry.Vec m := fun i =>
  (((t[i.val]?.getD #[])[j]?).getD false).toNat

theorem read_pack (b : Carry.Vec m) (L j : Nat) (hj : j < L) :
    read (pack b L) j = fun i => ((b i).testBit j).toNat := by
  funext i
  simp only [read, pack, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some,
    List.getElem?_toArray, encode_index L _ j hj]

theorem read_rhs (L : Nat) (a b c : Paired.Axis) (j : Nat) (hj : j < L)
    (i : Fin (2*(a.length+b.length+c.length))) :
    read (prepare (encodeAxis L a) (encodeAxis L b) (encodeAxis L c)).1 j i =
      Carry.digit (Paired.rhs a b c i) j := by
  rw [prepare_eq, read_pack _ _ _ hj]
  exact Nat.toNat_testBit _ _

end HookLean.Packed.Bits
