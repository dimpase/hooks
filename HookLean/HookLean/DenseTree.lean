import HookLean.DenseRun

/-!
# Charging the shared tree

The instrumented split has one materialized scan and two selections. Its
output stores both children. Grouping the first children before the second
children preserves increasing order of the accumulated low digits.
-/

namespace HookLean.Dense
open Carry

variable {α β : Type} {m : Nat}

/-- Instrument a list traversal, adding up its individual charges. -/
def meterMap (f : α → β × Nat) (xs : List α) : List β × Nat :=
  let ys := xs.map f
  (ys.map Prod.fst, (ys.map Prod.snd).sum)

theorem meterMap_result (f : α → β × Nat) (xs : List α) :
    (meterMap f xs).1 = xs.map fun x => (f x).1 := by
  simp only [meterMap, List.map_map, Function.comp_def]

theorem meterMap_le (f : α → β × Nat) (xs : List α) (B : Nat)
    (h : ∀ x ∈ xs, (f x).2 ≤ B) : (meterMap f xs).2 ≤ xs.length * B := by
  simp only [meterMap, List.map_map, Function.comp_def]
  exact sum_map_le _ _ B h

variable (p : Prices) (D : Nat)

def meterSplit (A : List (Column m)) (b : Vec m) (r : Fin m) (j : Nat) (x : StoredNode) :
    (StoredNode × StoredNode) × Nat :=
  let temp := meterPrepare p D (active A j) x.2
  let lo := meterFinish p D (leg b r (0+x.1)) j temp.1
  let hi := meterFinish p D (leg b r (2^j+x.1)) j temp.1
  (((0+x.1, lo.1), (2^j+x.1, hi.1)),
   temp.2 + lo.2 + hi.2 + A.length*p.filter + p.node)

theorem meterSplit_le (hd : 0 < D) (A : List (Column m)) (b : Vec m)
    (r : Fin m) (j : Nat) (x : StoredNode) :
    (meterSplit p D A b r j x).2 ≤ (2*D)^m * p.parent A.length :=
  parent_estimate p D hd m A.length (prepare_active_le p D A j x.2)
    (meterFinish_le ..) (meterFinish_le ..)

def meterNodes (A : List (Column m)) (b : Vec m) (r : Fin m) :
    Nat → List StoredNode × Nat
  | 0 =>
    let initial := meterBasis p D (zero : Vec m)
    ([(0,initial.1)], initial.2)
  | j+1 =>
    let prev := meterNodes A b r j
    let level := meterMap (meterSplit p D A b r j) prev.1
    (level.1.map Prod.fst ++ level.1.map Prod.snd, prev.2 + level.2)

theorem meterNodes_result (A : List (Column m)) (b : Vec m) (r : Fin m) (j : Nat) :
    (meterNodes p D A b r j).1 = nodes D A b r j := by
  induction j with
  | zero =>
    rw [meterNodes, nodes]
    simp only [meterBasis_result]
    rfl
  | succ j ih =>
    simp only [meterNodes, nodes, meterMap_result, ih, List.map_map, Function.comp_def,
      meterSplit, meterPrepare_result, meterFinish_result]

theorem meterNodes_le (hd : 0 < D) (A : List (Column m)) (b : Vec m)
    (r : Fin m) (j : Nat) :
    (meterNodes p D A b r j).2 ≤
      D^m * p.slot + (2^j-1) * ((2*D)^m * p.parent A.length) := by
  induction j with
  | zero =>
    rw [Nat.pow_zero, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact meterBasis_le p D (zero : Vec m)
  | succ j ih =>
    have he : 2^(j+1)-1 = 2^j-1 + 2^j := by
      have := Nat.two_pow_pos j
      rw [Nat.pow_succ]
      omega
    have hl := meterMap_le (meterSplit p D A b r j) (meterNodes p D A b r j).1 _
      (fun x _ => meterSplit_le p D hd A b r j x)
    rw [meterNodes_result, nodes_length] at hl
    rw [meterNodes, he, Nat.add_mul, ← Nat.add_assoc]
    apply Nat.add_le_add ih
    rw [meterNodes_result]
    exact hl

def meterLegs (A : List (Column m)) (b : Vec m) (r : Fin m) (j n : Nat) : List Int × Nat :=
  let tree := meterNodes p D A b r j
  let out := meterMap (fun x => (zeroEntry x.2, p.read + p.emit)) (tree.1.take n)
  (out.1, tree.2 + out.2)

theorem meterLegs_result (A : List (Column m)) (b : Vec m) (r : Fin m) (j n : Nat) :
    (meterLegs p D A b r j n).1 = allLegs D A b r j n := by
  simp only [meterLegs, meterNodes_result, meterMap_result, allLegs]

theorem meterLegs_le (hd : 0 < D) (A : List (Column m)) (b : Vec m)
    (r : Fin m) (j n : Nat) :
    (meterLegs p D A b r j n).2 ≤ (2*D)^m *
      (p.slot + (2^j-1)*p.parent A.length + n*(p.read+p.emit)) := by
  let xs := (meterNodes p D A b r j).1.take n
  have ho := meterMap_le (fun x => (zeroEntry x.2, p.read + p.emit)) xs
    (p.read + p.emit) (fun _ _ => Nat.le_refl _)
  have hl : xs.length ≤ n := List.length_take_le n _
  have ht := meterNodes_le p D hd A b r j
  have hs := slot_le p D m
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm _ (2^j-1)]
  exact Nat.add_le_add (Nat.le_trans ht (Nat.add_le_add_right hs _))
    (Nat.le_trans ho (Nat.le_trans (Nat.mul_le_mul_right _ hl)
      (Nat.le_mul_of_pos_left _ (temporary_pos D hd m))))

/- The two runs of the toy example perform three and seven parent scans
respectively. Exactly three subtractions occur in either computation. -/
example : meterValue {read := 1} 2 toy (fun _ => 5) 3 = (0,47) := by decide +kernel
example : (meterValue {write := 1} 2 toy (fun _ => 5) 3).2 = 36 := by decide +kernel
example : (meterValue {sub := 1} 2 toy (fun _ => 5) 3).2 = 3 := by decide +kernel
example : (meterLegs {sub := 1} 2 toy (fun _ => 0) 0 3 6).2 = 3 := by decide +kernel
example : (meterLegs {write := 1} 2 toy (fun _ => 0) 0 3 6).2 = 90 := by decide +kernel
example : (meterLegs {node := 1} 2 toy (fun _ => 0) 0 3 6).2 = 7 := by decide +kernel

end HookLean.Dense
