import HookLean.PackedDigits
import HookLean.TreeWork

/-!
# Balanced multiplication with stored integer columns

Each input column starts from one incoming carry and uses the same
stored scan as the vector algorithm. Internal nodes materialize their
products before returning. Thus a parent reads the two child matrices
by index, with no recomputation of subtrees.
-/

namespace HookLean.Packed
open Dense Products

variable {q m : Nat}

/-- Column-major storage. The outer index is the incoming state. -/
abbrev Matrix := Array (Array Int)

def encode (A : Mat q) : Matrix := Array.ofFn fun j => Array.ofFn fun i => A i j

def decode (q : Nat) (M : Matrix) : Mat q := fun i j =>
  ((M[j.val]?.getD #[])[i.val]?).getD 0

theorem decode_encode (A : Mat q) : decode q (encode A) = A := by
  funext i j
  simp only [decode, encode, Array.getElem?_ofFn, dite_eq_left j.isLt,
    dite_eq_left i.isLt, Option.getD_some]

def multiply (q : Nat) (A B : Matrix) : Matrix :=
  encode (mul (decode q A) (decode q B))

theorem multiply_encode (A B : Mat q) :
    multiply q (encode A) (encode B) = encode (mul A B) := by
  rw [multiply, decode_encode, decode_encode]

/-- The price is per integer multiply-accumulate at the block precision.
The input matrices are in increasing order of significance. -/
def tree (q : Nat) (price : Nat → Nat) (N : Nat) (ms : List Matrix) : Matrix × Nat :=
  if _h : ms.length ≤ 1 then
    match ms with
    | [] => (encode (fun i : Fin q => basis i), 0)
    | M :: _ => (M, 0)
  else
    let k := ms.length / 2
    let hi := tree q price N (ms.drop k)
    let lo := tree q price N (ms.take k)
    (multiply q hi.1 lo.1, hi.2 + lo.2 + q^3 * price (TreeWork.precision N ms.length))
termination_by ms.length
decreasing_by all_goals simp <;> omega

/-- Both the entries and the internal charge coincide with the verified
matrix specification. No work is charged for an identity at a singleton. -/
theorem tree_encode (price : Nat → Nat) (N : Nat) (ms : List (Mat q)) :
    tree q price N (ms.map encode) =
      Prod.map encode id (TreeWork.compute price N ms) := by
  fun_induction TreeWork.compute price N ms with
  | case1 ms h =>
    rw [tree, dite_eq_left (by simpa only [List.length_map] using h)]
    cases ms <;> rfl
  | case2 ms h k hi lo ih₁ ih₂ =>
    rw [tree, dite_eq_right (by simpa only [List.length_map] using h), List.length_map]
    dsimp only [hi, lo, k] at *
    rw [← List.map_drop, ← List.map_take, ih₁, ih₂]
    simp only [Prod.map, id_eq, multiply_encode]

variable (p : Prices) (D : Nat) (A : List (Carry.Column m)) (b : Carry.Vec m)

/-- Materialize one column of a digit matrix. -/
def column (t : Nat) (j : Fin (D^m)) : Array Int :=
  step D A b t (store D (unitAt (box D m j)))

/-- The same computation with a charge for initialization and the scan. -/
def meterColumn (t : Nat) (j : Fin (D^m)) : Array Int × Nat :=
  let init := meterBasis p D (box D m j)
  let out := meterDigit p D A b t init.1
  (out.1, init.2 + out.2)

theorem meterColumn_result (t : Nat) (j : Fin (D^m)) :
    (meterColumn p D A b t j).1 = column D A b t j := by
  simp only [meterColumn, meterBasis_result, meterDigit_result, column]

theorem meterColumn_le (hd : 0 < D) (t : Nat) (j : Fin (D^m)) :
    (meterColumn p D A b t j).2 ≤ (2*D)^m * (p.slot + p.parent A.length) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add (Nat.le_trans (meterBasis_le p D _) (slot_le p D m))
    (meterDigit_le p D A b t hd _)

def leaf (t : Nat) : Matrix := Array.ofFn (column D A b t)

theorem leaf_eq (hd : 0 < D) (t : Nat) :
    leaf D A b t = encode (digitMatrix (box D m) A b t) := by
  exact congrArg Array.ofFn (funext fun j => step_basis D hd A b t j)

def meterLeaf (t : Nat) : Matrix × Nat :=
  let cols := Array.ofFn (meterColumn p D A b t)
  (cols.map Prod.fst, (cols.toList.map Prod.snd).sum)

theorem meterLeaf_result (t : Nat) : (meterLeaf p D A b t).1 = leaf D A b t := by
  simp only [meterLeaf, Array.map_ofFn, Function.comp_def, meterColumn_result, leaf]

theorem meterLeaf_le (hd : 0 < D) (t : Nat) :
    (meterLeaf p D A b t).2 ≤ D^m * (2*D)^m * (p.slot + p.parent A.length) := by
  rw [meterLeaf, Nat.mul_assoc]
  simp only [Array.toList_ofFn]
  apply Nat.le_trans (sum_map_le _ _ ((2*D)^m * (p.slot + p.parent A.length)) ?_)
  · simp only [List.length_ofFn, Nat.le_refl]
  · intro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact meterColumn_le p D A b hd t j

/-- Column construction from a vector containing only the current digit. -/
def binaryColumn (t : Nat) (j : Fin (D^m)) : Array Int × Nat :=
  let init := meterBasis p D (box D m j)
  let out := meterPick p D A b t init.1
  (out.1, init.2 + out.2)

/-- All target access inside this matrix is indexed by the current
digit position and a coordinate index. -/
def binaryLeaf (T : Bits.Buffer) (t : Nat) : Matrix × Nat :=
  let cols := Array.ofFn (binaryColumn p D A (Bits.read T t) t)
  (cols.map Prod.fst, (cols.toList.map Prod.snd).sum)

theorem binaryLeaf_pack (t L : Nat) (ht : t < L) :
    binaryLeaf p D A (Bits.pack b L) t = meterLeaf p D A b t := by
  rw [binaryLeaf, Bits.read_pack _ _ _ ht]
  rfl

/-- Read each target from a single prepared binary buffer. The charge
includes one initialization and one scan per column. -/
def leavesFrom (T : Bits.Buffer) (L : Nat) : List Matrix × Nat :=
  let xs := (List.range L).map (binaryLeaf p D A T)
  (xs.map Prod.fst, (xs.map Prod.snd).sum)

/-- Specification for general right-hand sides. For paired axes
`Bits.prepare` constructs the buffer directly from binary tapes. -/
def leaves (L : Nat) : List Matrix × Nat :=
  leavesFrom p D A (Bits.pack b L) L

theorem leaves_eq (L : Nat) :
    leaves p D A b L =
      let xs := (List.range L).map (meterLeaf p D A b)
      (xs.map Prod.fst, (xs.map Prod.snd).sum) := by
  have h : (List.range L).map (binaryLeaf p D A (Bits.pack b L)) =
      (List.range L).map (meterLeaf p D A b) := by
    apply List.map_congr_left
    intro t ht
    exact binaryLeaf_pack p D A b t L (List.mem_range.mp ht)
  simp only [leaves, leavesFrom, h]

theorem leaves_result (hd : 0 < D) (L : Nat) :
    (leaves p D A b L).1 = (matrices (box D m) A b L).map encode := by
  simp only [leaves_eq, List.map_map, Function.comp_def, meterLeaf_result, leaf_eq D A b hd, matrices]

theorem leaves_le (hd : 0 < D) (L : Nat) :
    (leaves p D A b L).2 ≤ D^m * (2*D)^m * (p.slot + p.parent A.length) * L := by
  simp only [leaves_eq, List.map_map]
  rw [Nat.mul_comm _ L]
  simpa only [List.length_range] using
    sum_map_le (List.range L) (Prod.snd ∘ meterLeaf p D A b) _ (fun t _ => meterLeaf_le p D A b hd t)

end HookLean.Packed
