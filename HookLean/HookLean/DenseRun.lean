import HookLean.DensePrices

/-!
# Instrumented digit scans and matrix columns

A single `step` also computes one column of a digit matrix by starting
from the corresponding unit vector. A shared upper price allows two
parity selections, so it applies both to this computation and to a
parent in the hook tree.
-/

namespace HookLean.Dense
open Carry

variable {m : Nat}

def step (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat) (T : Array Int) :
    Array Int := finish D b j (prepare D (active A j) T)

theorem step_store (D : Nat) (hd : 0 < D) (A : List (Column m)) (b : Vec m) (j : Nat)
    (W : Table m) (hw : ∀ w, W w ≠ 0 → ∀ i, w i < D) :
    step D A b j (store D W) =
      store D (fun c => Carry.scan 1 (active A j) W (pick b j c)) := by
  rw [step, prepare, lookup_supported D hd W hw, scan_store _ (by omega), finish_store D hd]

/-- One column of the digit matrix, in increasing address order. -/
theorem step_basis (D : Nat) (hd : 0 < D) (A : List (Column m)) (b : Vec m) (j : Nat)
    (k : Fin (D^m)) :
    step D A b j (store D (Products.unitAt (Products.box D m k))) =
      Array.ofFn fun i => Products.digitMatrix (Products.box D m) A b j i k := by
  refine step_store D hd A b j _ ?_
  intro w hw i
  have h : ∀ t, w t = Products.box D m k t := by
    by_cases h : ∀ t, w t = Products.box D m k t
    · exact h
    · exact False.elim (hw (ite_eq_right h))
  rw [h i]
  exact box_lt D hd _ _

variable (p : Prices) (D : Nat)

def meterBasis (w : Vec m) : Array Int × Nat :=
  meterStore p D (fun x => (Products.unitAt w x, p.guard))

theorem meterBasis_result (w : Vec m) : (meterBasis p D w).1 = store D (Products.unitAt w) :=
  meterStore_result ..

theorem meterBasis_le (w : Vec m) : (meterBasis p D w).2 ≤ D^m * p.slot := by
  apply meterStore_slot_le
  intro x; dsimp only; omega

def meterStep (A : List (Column m)) (b : Vec m) (j : Nat) (T : Array Int) :
    Array Int × Nat :=
  let temp := meterPrepare p D (active A j) T
  let out := meterFinish p D b j temp.1
  (out.1, temp.2 + out.2 + A.length * p.filter + p.node)

theorem meterStep_result (A : List (Column m)) (b : Vec m) (j : Nat) (T : Array Int) :
    (meterStep p D A b j T).1 = step D A b j T := by
  simp only [meterStep, meterPrepare_result, meterFinish_result, step]

theorem slot_le (m : Nat) : D^m * p.slot ≤ (2*D)^m * p.slot :=
  Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)

theorem temporary_pos (hd : 0 < D) (m : Nat) : 0 < (2*D)^m := Nat.pow_pos (by omega)

/-- Charge the common scan once and allow the prices of two children. -/
theorem parent_estimate (hd : 0 < D) (m N : Nat) {S F G : Nat}
    (hs : S ≤ (N+1) * ((2*D)^m * p.slot))
    (hf : F ≤ D^m * p.slot) (hg : G ≤ D^m * p.slot) :
    S + F + G + N*p.filter + p.node ≤ (2*D)^m * p.parent N := by
  have hslot := slot_le p D m
  have hpos := temporary_pos D hd m
  have hfil := Nat.le_mul_of_pos_left (N * p.filter) hpos
  have hnode := Nat.le_mul_of_pos_left p.node hpos
  rw [Prices.parent, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ (N+3),
    Nat.succ_mul (N+2), Nat.succ_mul (N+1)]
  omega

theorem prepare_active_le (A : List (Column m)) (j : Nat) (T : Array Int) :
    (meterPrepare p D (active A j) T).2 ≤ (A.length+1) * ((2*D)^m * p.slot) :=
  Nat.le_trans (meterPrepare_le ..) (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (List.length_filter_le _ A) 1))

theorem meterStep_le (hd : 0 < D) (A : List (Column m)) (b : Vec m) (j : Nat)
    (T : Array Int) :
    (meterStep p D A b j T).2 ≤ (2*D)^m * p.parent A.length := by
  exact parent_estimate p D hd m A.length (G := 0) (prepare_active_le p D A j T)
    (meterFinish_le p D b j _) (Nat.zero_le _)

/-- The measured version of every carry table, starting with a single
unit at the origin. -/
def meterTable (A : List (Column m)) (b : Vec m) : Nat → Array Int × Nat
  | 0 => meterBasis p D (zero : Vec m)
  | j+1 =>
    let prev := meterTable A b j
    let next := meterStep p D A b j prev.1
    (next.1, prev.2 + next.2)

theorem meterTable_result (A : List (Column m)) (b : Vec m) (j : Nat) :
    (meterTable p D A b j).1 = table D A b j := by
  induction j with
  | zero => exact meterBasis_result p D (zero : Vec m)
  | succ j ih =>
    simp only [meterTable, meterStep_result, ih, table, step]

theorem meterTable_le (hd : 0 < D) (A : List (Column m)) (b : Vec m) (j : Nat) :
    (meterTable p D A b j).2 ≤ D^m * p.slot + j * ((2*D)^m * p.parent A.length) := by
  induction j with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact meterBasis_le p D (zero : Vec m)
  | succ j ih =>
    rw [meterTable, Nat.succ_mul j, ← Nat.add_assoc]
    exact Nat.add_le_add ih (meterStep_le p D hd A b j _)

def meterValue (A : List (Column m)) (b : Vec m) (j : Nat) : Int × Nat :=
  let out := meterTable p D A b j
  (zeroEntry out.1, out.2 + p.read)

theorem meterValue_result (A : List (Column m)) (b : Vec m) (j : Nat) :
    (meterValue p D A b j).1 = value D A b j := by
  simp only [meterValue, meterTable_result, value]

theorem meterValue_le (hd : 0 < D) (A : List (Column m)) (b : Vec m) (j : Nat) :
    (meterValue p D A b j).2 ≤ (2*D)^m * (p.slot + j*p.parent A.length + p.read) := by
  have ht := meterTable_le p D hd A b j
  have hs := slot_le p D m
  have hr := Nat.le_mul_of_pos_left p.read (temporary_pos D hd m)
  rw [meterValue, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ j]
  dsimp only
  omega

end HookLean.Dense
