import HookLean.DenseBounds

/-!
# Charging stored-table operations

A price is attached to each kind of operation of the dense algorithm.
Setting one field to one and the others to zero gives the corresponding
counter. Prices may instead be upper bounds for costs in a chosen access
model. In particular a read includes the bounds test, address calculation
and array access when in range. The price for a state includes decoding
its vector from the array index. Guard and parity selection prices cover
all coordinates. These are operations of the mathematical implementation,
excluding the bookkeeping used to instrument it.
-/

namespace HookLean.Dense
open Carry

variable {m : Nat}

structure Prices where
  /-- One checked lookup, or a direct read at address zero. -/
  read : Nat := 0
  /-- One stored entry of an integer array. -/
  write : Nat := 0
  /-- Decode an index into a state vector. -/
  state : Nat := 0
  /-- Test a start state or a column's coordinatewise guard. -/
  guard : Nat := 0
  /-- One addition of signed counts. -/
  add : Nat := 0
  /-- One subtraction of signed counts. -/
  sub : Nat := 0
  /-- Compute the vector selected by the target digits and the carry. -/
  pick : Nat := 0
  /-- Check one column for activity at this digit. -/
  filter : Nat := 0
  /-- Bookkeeping for one processed digit or one split of a tree node. -/
  node : Nat := 0
  /-- Apply a sign by parity and possible negation. -/
  sign : Nat := 0
  /-- Form a phase exponent from the legs of three axes. -/
  phase : Nat := 0
  /-- Emit a scalar in an output or intermediate list. -/
  emit : Nat := 0
  deriving Repr

/-- Common upper price of a stored entry during initialization, lifting,
column update or parity selection. -/
def Prices.slot (p : Prices) : Nat :=
  p.state + p.write + (p.guard + p.read + p.read + p.add + p.sub + p.pick)

/-- An upper price per temporary state of processing one parent with
`N` columns, allowing both parity selections. -/
def Prices.parent (p : Prices) (N : Nat) : Nat :=
  (N+3)*p.slot + N*p.filter + p.node

theorem Prices.parent_mono (p : Prices) {N M : Nat} (h : N ≤ M) :
    p.parent N ≤ p.parent M :=
  Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 3))
    (Nat.mul_le_mul_right _ h)) _

theorem sum_map_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

variable (p : Prices) (D : Nat)

/-- Instrument the primitive array constructor. Each generated element
has both a value and its evaluation charge. -/
def meterStore (F : Vec m → Int × Nat) : Array Int × Nat :=
  let cells := Array.ofFn fun i => F (Products.box D m i)
  (cells.map Prod.fst, D^m * (p.state + p.write) + (cells.toList.map Prod.snd).sum)

theorem meterStore_result (F : Vec m → Int × Nat) :
    (meterStore p D F).1 = store D (fun w => (F w).1) := by
  simp only [meterStore, store, Array.map_ofFn, Function.comp_def]

theorem meterStore_le (F : Vec m → Int × Nat) (B : Nat) (h : ∀ w, (F w).2 ≤ B) :
    (meterStore p D F).2 ≤ D^m * (p.state + p.write + B) := by
  let rows := Array.ofFn fun i => F (Products.box D m i)
  have hl : rows.toList.length = D^m := by simp [rows]
  have hc := sum_map_le rows.toList Prod.snd B (fun y hy => by
    rw [show rows.toList = List.ofFn (fun i => F (Products.box D m i)) from Array.toList_ofFn]
      at hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact h _)
  rw [hl] at hc
  rw [Nat.mul_add]
  exact Nat.add_le_add_left hc _

theorem meterStore_slot_le (F : Vec m → Int × Nat)
    (h : ∀ w, (F w).2 ≤ p.guard + p.read + p.read + p.add + p.sub + p.pick) :
    (meterStore p D F).2 ≤ D^m * p.slot := meterStore_le p D F _ h

/-- Charge exactly one read if the guard fails, otherwise two reads
and the signed arithmetic operation selected by the column. -/
def meterCell (v : Column m) (T : Array Int) (w : Vec m) : Int × Nat :=
  let x := lookup D T w
  if ∀ i, v.coeff i ≤ w i then
    let y := lookup D T (fun i => w i - v.coeff i)
    if v.marked then (x-y, p.guard + p.read + p.read + p.sub)
    else (x+y, p.guard + p.read + p.read + p.add)
  else (x, p.guard + p.read)

theorem meterCell_result (v : Column m) (T : Array Int) (w : Vec m) :
    (meterCell p D v T w).1 = cell D v T w := by
  simp only [meterCell, cell]
  split
  · split <;> rfl
  · rfl

def meterUpdate (v : Column m) (T : Array Int) : Array Int × Nat :=
  meterStore p D (meterCell p D v T)

theorem meterUpdate_result (v : Column m) (T : Array Int) :
    (meterUpdate p D v T).1 = update D v T := by
  simp only [meterUpdate, meterStore_result, meterCell_result, update]

theorem meterUpdate_le (v : Column m) (T : Array Int) :
    (meterUpdate p D v T).2 ≤ D^m * p.slot := by
  apply meterStore_slot_le
  intro w
  simp only [meterCell]
  split
  · split <;> dsimp only <;> omega
  · dsimp only; omega

def meterScan : List (Column m) → Array Int → Array Int × Nat
  | [], T => (T,0)
  | v::vs, T =>
    let old := meterScan vs T
    let next := meterUpdate p D v old.1
    (next.1, old.2 + next.2)

theorem meterScan_result (vs : List (Column m)) (T : Array Int) :
    (meterScan p D vs T).1 = scan D vs T := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [meterScan]
    dsimp only
    rw [meterUpdate_result, ih]
    rfl

theorem meterScan_le (vs : List (Column m)) (T : Array Int) :
    (meterScan p D vs T).2 ≤ vs.length * (D^m * p.slot) := by
  induction vs with
  | nil => simp [meterScan]
  | cons v vs ih =>
    rw [meterScan, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add ih (meterUpdate_le p D v _)

def meterPrepare (vs : List (Column m)) (T : Array Int) : Array Int × Nat :=
  let base := meterStore p (2*D) (fun w : Vec m => (lookup D T w, p.read))
  let next := meterScan p (2*D) vs base.1
  (next.1, next.2 + base.2)

theorem meterPrepare_result (vs : List (Column m)) (T : Array Int) :
    (meterPrepare p D vs T).1 = prepare D vs T := by
  simp only [meterPrepare, meterScan_result, meterStore_result, prepare]

theorem meterPrepare_le (vs : List (Column m)) (T : Array Int) :
    (meterPrepare p D vs T).2 ≤ (vs.length+1) * ((2*D)^m * p.slot) := by
  rw [meterPrepare, Nat.succ_mul vs.length]
  apply Nat.add_le_add (meterScan_le ..)
  apply meterStore_slot_le
  intro w; dsimp only; omega

def meterFinish (b : Vec m) (j : Nat) (T : Array Int) : Array Int × Nat :=
  meterStore p D (fun c => (lookup (2*D) T (pick b j c), p.pick + p.read))

theorem meterFinish_result (b : Vec m) (j : Nat) (T : Array Int) :
    (meterFinish p D b j T).1 = finish D b j T := by
  simp only [meterFinish, meterStore_result, finish]

theorem meterFinish_le (b : Vec m) (j : Nat) (T : Array Int) :
    (meterFinish p D b j T).2 ≤ D^m * p.slot := by
  apply meterStore_slot_le
  intro w; dsimp only; omega

end HookLean.Dense
