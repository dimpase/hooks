import HookLean.ForwardGen

/-!
# A column update with a shifted copy

Both copies of the old table are read in order. The shifted copy
contains zero words wherever the guard fails. A final scan adds or
subtracts word pairs, charging the more expensive of the two operations
and three word transfers per position.
-/

namespace HookLean.BitModel.Index.Forward
open Carry Dense BinaryWord PlanWork

variable {W s m I D U : Nat}

theorem zip_ofFn {n : Nat} {α β γ : Type} (f : α → β → γ) (x : Fin n → α) (y : Fin n → β) :
    (List.ofFn x).zipWith f (List.ofFn y) = List.ofFn (fun i => f (x i) (y i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ, List.ofFn_succ, List.zipWith_cons_cons, ih, List.ofFn_succ]

def combineWord (neg : Bool) (x y : Word) : Word × Nat :=
  if neg then sub x y else add x y

theorem combineWord_spec (s : Nat) (neg : Bool) (x y : Int) :
    (combineWord neg (encode s x) (encode s y)).1 =
      encode s (if neg then x-y else x+y) ∧
    (combineWord neg (encode s x) (encode s y)).2 ≤ 12*s := by
  cases neg <;> simp [combineWord, add_encode, sub_encode] <;> omega

def zipTable (W s : Nat) (neg : Bool) (x y : TableBits) : TableBits × Nat :=
  let z := x.toList.zipWith (fun u v => (combineWord neg u v).1) y.toList
  (z.toArray, x.size * (12*s + 3*transfer W s))

theorem zipTable_spec (W s I D : Nat) (neg : Bool) (F G : Table m) :
    Refines (pack s) (zipTable W s neg (pack s (Dense.store D F)) (pack s (Dense.store D G)))
      (Dense.store D (fun w => if neg then F w - G w else F w + G w), D^m*(4*piece W s m I)) := by
  have h := Nat.le_refl (piece W s m I)
  constructor
  · simp only [zipTable, pack, Dense.store, Array.map_ofFn, Array.toList_ofFn,
      zip_ofFn, List.toArray_ofFn, Function.comp_def, (combineWord_spec ..).1]
  · simp only [zipTable, pack, Array.size_map, store_size]
    apply Nat.mul_le_mul_left
    have := transfer_le h
    have := sub_le h
    omega

theorem displaced_cell (D : Nat) (v : BinaryColumn m) (T : Array Int) (w : Vec m) :
    (if v.marked then lookup D T w - displaced D v.decode.coeff T w
      else lookup D T w + displaced D v.decode.coeff T w) = Dense.cell D v.decode T w := by
  have h : v.decode.marked = v.marked := rfl
  by_cases hv : ∀ i, v.decode.coeff i ≤ w i <;> cases hneg : v.marked <;>
    simp [Dense.cell, displaced, hv, h, hneg]

end HookLean.BitModel.Index.Forward

namespace HookLean.BitModel.Index
open Carry Dense BinaryWord PlanWork Forward
variable {W s m I D U : Nat}

/-- Shift and add or subtract by sequential passes only. -/
def update (W s D : Nat) (v : BinaryColumn m) (T : TableBits) :=
  let x := route W s D (D^m) (padAt (m := m) W D) T
  let y := route W s D (D^m) (shiftAt W D v) T
  let z := zipTable W s v.marked x.1 y.1
  (z.1, x.2+y.2+z.2)

theorem update_bound (hd : Space W D m) (v : BinaryColumn m) (s I : Nat) (T : Array Int) :
    Refines (pack s) (update W s D v (pack s T)) (Dense.update D v.decode T, D^m*units W s m I) := by
  have hx := pad_spec hd hd (Nat.le_refl D) s I T
  have hy := shift_spec hd v s I T
  have hz := zipTable_spec W s I D v.marked (lookup (m := m) D T) (displaced D v.decode.coeff T)
  simp only [update, hx.1, hy.1]
  constructor
  · simpa only [Dense.update, displaced_cell] using hz.1
  · apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add hx.2 hy.2) hz.2)
    rw [← Nat.mul_add, ← Nat.mul_add, units]
    apply Nat.mul_le_mul_left
    omega

theorem update_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (v : BinaryColumn m) (T : Array Int) :
    Refines (pack s) (update W s D v (pack s T)) (meterUpdate (uniform U) D v.decode T) := by
  have h := update_bound hd v s I T
  refine ⟨h.1.trans (congrArg (pack s) (meterUpdate_result ..).symm), Nat.le_trans h.2 ?_⟩
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans hu (Nat.le_add_right U U)))
    (Nat.le_add_right _ _)

end HookLean.BitModel.Index
