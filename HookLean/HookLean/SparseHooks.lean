import HookLean.SparseDigits
import HookLean.AllHooks

/-!
# Sparse computation for the shared tree of hook lengths

The last target is variable. Its remaining upper bound at depth j
is the all-ones word of length L-j. All other coordinates use their
exact residual bounds. Scan each parent once before selecting its two
parity classes. Keeping the lower child list first gives leg order.
-/

namespace HookLean.Sparse
open Carry

variable {m : Nat}

def limit (b : Vec m) (r : Fin m) (L j : Nat) : Vec m :=
  leg (residual b j) r (2^(L-j)-1)

theorem leg_inside {b : Vec m} {r : Fin m} {L j : Nat} (hj : j < L)
    {w : Vec m} (h : Inside (limit b r L (j+1)) w) (t : Nat) :
    Inside (limit b r L j) (pick (leg b r t) j w) := by
  intro i
  have hi := h i
  by_cases hr : i = r
  · subst i
    simp only [limit, leg, ↓reduceIte, pick] at hi ⊢
    rw [show L-j = (L-(j+1))+1 by omega, Nat.pow_succ]
    have : digit t j < 2 := Nat.mod_lt _ (by decide)
    have hp : 0 < 2^(L-(j+1)) := Nat.two_pow_pos _
    omega
  · simp only [limit, leg, hr, ↓reduceIte, pick, residual, digit] at hi ⊢
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hi
    omega

abbrev Entry (m : Nat) := Nat × States m

def layers (A : List (Column m)) (b : Vec m) (r : Fin m) (L : Nat) :
    Nat → List (Entry m)
  | 0 => [(0, initial m)]
  | j+1 =>
    let parents := (layers A b r L j).map fun x =>
      (x.1, columns (limit b r L j) (active A j) x.2)
    let children (t : Nat) := parents.map fun x =>
      (t+x.1, extract (leg b r (t+x.1)) j x.2)
    children 0 ++ children (2^j)

theorem layer_order (A : List (Column m)) (b : Vec m) (r : Fin m) (L j : Nat) :
    (layers A b r L j).map Prod.fst = List.range (2^j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [layers, Nat.pow_succ, Nat.mul_two, List.range_add, ← ih]
    simp only [List.map_append, List.map_map, Function.comp_def, Nat.zero_add]

theorem layer_agrees (A : List (Column m)) (b : Vec m) (r : Fin m) (L j : Nat)
    (hj : j ≤ L) (x : Entry m) (hx : x ∈ layers A b r L j) :
    Agrees (limit b r L j) x.2 (table A (leg b r x.1) j) := by
  induction j generalizing x with
  | zero =>
    obtain rfl := List.mem_singleton.mp hx
    exact initial_agrees _
  | succ j ih =>
    simp only [layers, List.mem_append, List.mem_map, Nat.zero_add] at hx
    rcases hx with ⟨_,⟨p,hp,rfl⟩,rfl⟩ | ⟨_,⟨p,hp,rfl⟩,rfl⟩ <;>
      intro w hw <;> simp only [extract_value, table, hook_sharing] <;>
      exact columns_agree (active A j) (ih (by omega) p hp) _ (leg_inside hj hw _)

def legs (A : List (Column m)) (b : Vec m) (r : Fin m) (L n : Nat) :=
  ((layers A b r L L).take n).map fun x => value x.2 zero

theorem legs_eq (A : List (Column m)) (b : Vec m) (r : Fin m) (L n : Nat) :
    legs A b r L n = allLegs A b r L n := by
  rw [legs, allLegs, nodes_correct, ← layer_order A b r L L,
    ← List.map_take, ← List.map_take, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x hx
  exact layer_agrees A b r L L (Nat.le_refl _) x (List.mem_of_mem_take hx)
    zero (fun _ => Nat.zero_le _)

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

end HookLean.Sparse
