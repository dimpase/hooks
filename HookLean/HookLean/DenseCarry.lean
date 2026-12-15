import HookLean.DenseTable

/-!
# Digit scans and the shared tree with stored arrays

Carry tables have side `D`. The scan for a single digit uses temporary
tables of side `2*D`. Each parent in the hook tree is scanned once. The
two children read the same final temporary array at different addresses.
-/

namespace HookLean.Dense
open Carry

variable {m : Nat}

/-- Extend a carry table by zero and scan all active columns. -/
def prepare (D : Nat) (vs : List (Column m)) (T : Array Int) : Array Int :=
  scan (2*D) vs (store (2*D) (lookup D T : Table m))

/-- Select the entries with the required parity, dividing the excess by two. -/
def finish (D : Nat) (b : Vec m) (j : Nat) (T : Array Int) : Array Int :=
  store D (fun c => lookup (2*D) T (pick b j c))

def table (D : Nat) (A : List (Column m)) (b : Vec m) : Nat → Array Int
  | 0 => store D (start : Table m)
  | j+1 => finish D b j (prepare D (active A j) (table D A b j))

/-- The zero carry has address zero in every dimension. -/
def zeroEntry (T : Array Int) : Int := T[0]?.getD 0

def value (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat) : Int :=
  zeroEntry (table D A b j)

theorem zeroEntry_store (D : Nat) (hd : 0 < D) (W : Table m) :
    zeroEntry (store D W) = W zero := by
  rw [zeroEntry, store, Array.getElem?_ofFn, dite_eq_left (Nat.pow_pos hd), Products.box_zero D m hd]
  rfl

theorem prepare_store (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (j : Nat) (vs : List (Column m)) :
    prepare D vs (store D (Carry.table A b j)) =
      store (2*D) (Carry.scan 1 vs (Carry.table A b j)) := by
  have h := lookup_supported D hd (Carry.table A b j)
    (fun w hw i => carry_bound A b D hd i (hr i) j w hw)
  rw [prepare, h, scan_store (2*D) (by omega)]

theorem pick_lt (D : Nat) (b : Vec m) (j : Nat) (c : Vec m)
    (hc : ∀ i, c i < D) (i : Fin m) : pick b j c i < 2*D := by
  unfold pick digit
  have := Nat.mod_lt (b i / 2^j) (by decide : 0 < 2)
  specialize hc i
  omega

theorem finish_store (D : Nat) (hd : 0 < D) (b : Vec m) (j : Nat) (W : Table m) :
    finish D b j (store (2*D) W) = store D (fun c => W (pick b j c)) :=
  store_congr hd (fun c hc => lookup_store (2*D) (by omega) W _ (pick_lt D b j c hc))

theorem table_store (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (j : Nat) :
    table D A b j = store D (Carry.table A b j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [table, ih, prepare_store D hd A hr, finish_store D hd]
    rfl

/-- The stored table agrees at every carry, including outside the box. -/
theorem table_correct (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (j : Nat) :
    lookup D (table D A b j) = Carry.table A b j := by
  rw [table_store D hd A hr]
  exact lookup_supported D hd _ (fun w hw i => carry_bound A b D hd i (hr i) j w hw)

theorem value_correct (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (j : Nat) :
    value D A b j = Carry.table A b j zero := by
  rw [value, table_store D hd A hr, zeroEntry_store D hd]

theorem value_exact (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (j : Nat) (hb : ∀ i, b i < 2^j) :
    value D A b j = histogram (assignments A j) b := by
  rw [value_correct D hd A hr, exact_count A b j hb]

/-! ### Sharing the temporary arrays between siblings -/

abbrev StoredNode := Nat × Array Int

def nodes (D : Nat) (A : List (Column m)) (b : Vec m) (r : Fin m) :
    Nat → List StoredNode
  | 0 => [(0, store D (start : Table m))]
  | j+1 =>
    let parents := (nodes D A b r j).map fun p =>
      (p.1, prepare D (active A j) p.2)
    let children (t : Nat) := parents.map fun p =>
      (t+p.1, finish D (leg b r (t+p.1)) j p.2)
    children 0 ++ children (2^j)

def allLegs (D : Nat) (A : List (Column m)) (b : Vec m) (r : Fin m)
    (j n : Nat) : List Int :=
  ((nodes D A b r j).take n).map fun p => zeroEntry p.2

theorem nodes_store (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (r : Fin m) (j : Nat) :
    nodes D A b r j = (Carry.nodes A b r j).map fun p => (p.1, store D p.2) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nodes, Carry.nodes, ih, Carry.nodes_correct]
    simp only [List.map_map, List.map_append, Function.comp_def,
      prepare_store D hd A hr, finish_store D hd]

theorem nodes_correct (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (r : Fin m) (j : Nat) :
    nodes D A b r j = (List.range (2^j)).map fun a => (a, table D A (leg b r a) j) := by
  rw [nodes_store D hd A hr, Carry.nodes_correct]
  simp only [List.map_map, Function.comp_def, table_store D hd A hr]

theorem allLegs_correct (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (r : Fin m) (j n : Nat) :
    allLegs D A b r j n = Carry.allLegs A b r j n := by
  rw [allLegs, nodes_store D hd A hr, Carry.allLegs, ← List.map_take, List.map_map]
  simp only [Function.comp_def, zeroEntry_store D hd]

/-- A small signed example with cancellation and a variable first target. -/
example : value 2 toy (fun _ => 5) 3 = 0 := by decide +kernel
example : allLegs 2 toy (fun _ => 0) 0 3 6 = [1,0,0,0,0,0] := by decide +kernel

end HookLean.Dense
