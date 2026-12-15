import HookLean.LaneDigits
import HookLean.SparseHooks

/-!
# Packed hook lists with a variable parity row

The hook leg is free during a shared parent scan. Its row is
reserved until the two children are selected. Every other row can
still be tested as soon as its last contributing column is processed.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat}

theorem limit_le (b : Vec m) (r : Fin m) (L j : Nat) :
    Inside (limit b r L 0) (limit b r L j) := by
  intro i
  simp only [limit, leg, Nat.sub_zero, residual, Nat.pow_zero, Nat.div_one]
  split
  · exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (Nat.sub_le L j)) _
  · exact Nat.div_le_self _ _

theorem leg_needed (b w : Vec m) (r : Fin m) (j u : Nat) :
    Needed b j (leg zero r 1) (pick (leg b r u) j w) := by
  intro i hi
  by_cases he : i = r
  · simp [leg, he] at hi
  · simp only [leg, he, ↓reduceIte, pick, Nat.add_mul_mod_self_left, digit, Nat.mod_mod]

abbrev Entry (z : Vector Nat m) := Nat × States z.get

def layers (A : List (Column m)) (b : Vec m) (r : Fin m) (L : Nat) (z : Vector Nat m) :
    Nat → List (Entry z)
  | 0 => [(0, initial z.get)]
  | j+1 =>
    let D := digitWord z.get b j
    let ops := program (clip_le z.get (limit b r L j)) (active A j) (leg zero r 1)
    let parents := (layers A b r L z j).map fun x =>
      (x.1, columns ops D x.2)
    let children (t : Nat) := parents.map fun x =>
      (t+x.1, extract (leg b r (t+x.1)) j x.2)
    children 0 ++ children (2^j)

theorem layer_order (A : List (Column m)) (b : Vec m) (r : Fin m) (L j : Nat) (z : Vector Nat m) :
    (layers A b r L z j).map Prod.fst = List.range (2^j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layers, Nat.pow_succ, Nat.mul_two, List.range_add, ← ih]
    simp only [List.map_append, List.map_map, Function.comp_def, Nat.zero_add]

private theorem child {A : List (Column m)} {b : Vec m} {r : Fin m} {L j u : Nat}
    (hj : j < L) {T : States (layout A (limit b r L 0)).get}
    (h : Agrees (clip (layout A (limit b r L 0)).get (limit b r L j)).get T
      (table A (leg b r u) j)) :
    Agrees (clip (layout A (limit b r L 0)).get (limit b r L (j+1))).get
      (extract (leg b r u) j (columns
        (program (clip_le _ (limit b r L j)) (active A j) (leg zero r 1))
        (digitWord (layout A (limit b r L 0)).get b j) T))
      (table A (leg b r u) (j+1)) :=
  extract_agrees (limit_le b r L j) (fun _ hw => leg_inside hj hw _)
    (fun w hw => columns_agree (clip_le _ _) b j _ _ h _ hw (leg_needed b w r j u))

theorem layer_agrees (A : List (Column m)) (b : Vec m) (r : Fin m) (L j : Nat)
    (hj : j ≤ L) (x : Entry (layout A (limit b r L 0)))
    (hx : x ∈ layers A b r L (layout A (limit b r L 0)) j) :
    Agrees (clip (layout A (limit b r L 0)).get (limit b r L j)).get
      x.2 (table A (leg b r x.1) j) := by
  induction j generalizing x with
  | zero =>
    obtain rfl := List.mem_singleton.mp hx
    exact initial_agrees _ _
  | succ j ih =>
    simp only [layers, List.mem_append, List.mem_map, Nat.zero_add] at hx
    rcases hx with ⟨_,⟨p,hp,rfl⟩,rfl⟩ | ⟨_,⟨p,hp,rfl⟩,rfl⟩
    · exact child hj (ih (by omega) p hp)
    · apply child hj
      rw [hook_sharing]
      exact ih (by omega) p hp

def legs (A : List (Column m)) (b : Vec m) (r : Fin m) (L n : Nat) :=
  ((layers A b r L (layout A (limit b r L 0)) L).take n).map fun x => atZero x.2

theorem legs_eq (A : List (Column m)) (b : Vec m) (r : Fin m) (L n : Nat) :
    legs A b r L n = allLegs A b r L n := by
  rw [legs, allLegs, nodes_correct, ← layer_order A b r L L (layout A (limit b r L 0)),
    ← List.map_take, ← List.map_take, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact layer_agrees A b r L L (Nat.le_refl _) x (List.mem_of_mem_take hx)
    zero (zero_inside _) _

open Paired

def row (a b : Axis) (n : Nat) : List Int :=
  List.zipWith (fun t v => phase a b (hook n t) * v) (List.range n)
    (legs (system a.length b.length 1) (rhs a b (hook n 0)) (lastRow a b) (n.log2+1) n)

theorem row_eq (a b : Axis) (n : Nat) : row a b n = Paired.hooks a b n := by
  rw [row, legs_eq]
  rfl

def accumulate (n : Nat) (p : PlanPair) (acc : List Int) : List Int :=
  let s := (-1 : Int) ^ (p.1.1 + p.2.1)
  List.zipWith (fun x y => s * x + y) (row p.1.2 p.2.2 n) acc

def hooks (a b : Axis) : List Int :=
  (pairs (plans a) (plans b)).foldr (accumulate (size a)) (List.replicate (size a) 0)

theorem hooks_eq (a b : Axis) : hooks a b = Paired.allHooks a b (size a) := by
  have he : accumulate (size a) = addRow (size a) := by
    funext p acc
    rw [accumulate, row_eq]
    rfl
  rw [hooks, he]
  rfl

end HookLean.Sparse.Lanes
