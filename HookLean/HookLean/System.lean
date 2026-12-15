import HookLean.PlanWork
import HookLean.DenseCounts

/-!
# Building and storing the binary column system

The compiler emits an array of Boolean coefficients and a sign bit for
each cell and slack. A descriptor visit, a write of a coefficient
(including the three plane tests), and a write of a sign flag each use
one setup unit. The compiler also charges for the index lists, shifts,
intermediate Cartesian products and the final concatenation.
-/

namespace HookLean.PlanWork
open Carry Paired Dense

/-- Stored coefficients, indexed in the order of the paired equations. -/
structure BinaryColumn (m : Nat) where
  coeff : Vector Bool m
  marked : Bool
  deriving Repr, DecidableEq

variable {m : Nat}

/-- The view of a stored column used throughout the carry recurrence. -/
def BinaryColumn.decode (v : BinaryColumn m) : Column m :=
  ⟨fun i => v.coeff[i.val].toNat, v.marked⟩

def writeCell (m : Nat) (x : (Nat × Nat × Nat) × Pattern) : BinaryColumn m × Nat :=
  let t := x.1
  let s := x.2
  let entries := Vector.ofFn fun r : Fin m =>
    hits r.val t.1 s.1 || hits r.val t.2.1 s.2.1 || hits r.val t.2.2 s.2.2
  (⟨entries,marked s⟩, m+2)

def writeSlack (m i : Nat) : BinaryColumn m × Nat :=
  (⟨Vector.ofFn (fun r : Fin m => r.val == 2*i+1),false⟩, m+2)

theorem writeCell_result (m : Nat) (x : (Nat × Nat × Nat) × Pattern) :
    (writeCell m x).1.decode = Paired.cell m x.1 x.2 := by
  simp only [writeCell, BinaryColumn.decode, Vector.getElem_ofFn, Paired.cell]

theorem writeSlack_result (m i : Nat) :
    (writeSlack m i).1.decode = slack m i := by
  simp only [writeSlack, BinaryColumn.decode, Vector.getElem_ofFn, slack]

/-- First generate the descriptor triples, then all eight patterns on
each triple, then append the slack columns. -/
def compileColumns (d e f : Nat) : List (BinaryColumn (2*(d+e+f))) × Nat :=
  let s := d+e+f
  let m := 2*s
  let yz := cross ((List.range e).map (d + ·)) ((List.range f).map (d+e + ·))
  let xyz := cross (List.range d) yz.1
  let cells := cross xyz.1 patterns
  let entries := meterMap (writeCell m) cells.1
  let slacks := meterMap (writeSlack m) (List.range s)
  (entries.1 ++ slacks.1,
    d + 2*e + 2*f + s + patterns.length + yz.2 + xyz.2 + cells.2 +
    entries.2 + slacks.2 + entries.1.length)

theorem compileColumns_result (d e f : Nat) :
    (compileColumns d e f).1.map BinaryColumn.decode = system d e f := by
  simp only [compileColumns, cross, meterMap_result, List.map_append, List.map_map,
    Function.comp_def, writeCell_result, writeSlack_result, system, blocks]

/-- The part of the construction allowance reserved for columns. -/
def compileOther (d e f : Nat) : Nat :=
  ((system d e f).length+1)*(2*(d+e+f)+8) + 3*(e*f) + 4*(d+e+f)

theorem compileColumns_le (d e f : Nat) :
    (compileColumns d e f).2 ≤ compileOther d e f := by
  rw [compileColumns]
  dsimp only
  rw [meterMap_exact _ _ (2*(d+e+f)+2) (fun _ => rfl),
    meterMap_exact _ _ (2*(d+e+f)+2) (fun _ => rfl)]
  simp only [compileOther, system, blocks, meterMap_result, cross, List.length_append,
    List.length_map, pairs_length, List.length_range, show patterns.length = 8 by rfl]
  rw [Nat.add_mul _ 1 (2*(d+e+f)+8), Nat.one_mul, Nat.add_mul _ (d+e+f)]
  simp only [Nat.mul_add]
  omega

theorem compileCost_le (d e f : Nat) :
    (compileColumns d e f).2 + 2*(d+e+f)*(2*(d+e+f)+3)+1 ≤ compileCost d e f :=
  Nat.add_le_add_right (Nat.add_le_add_right (compileColumns_le d e f) _) _

end HookLean.PlanWork
