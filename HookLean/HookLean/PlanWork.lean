import HookLean.DenseTree
import HookLean.StateBound

/-!
# Work to enumerate the input plans

We charge a list traversal by the number of entries visited. Inserting a
leg pays for all prefix copies, and the subsequent flat maps pay for all
entries of their concatenations. These bounds apply even to inputs with
repeated coordinates.
-/

namespace HookLean.PlanWork
open Paired Dense

abbrev Ordering := Nat × List Nat

/-- Insert at every position, charging a new head and each copy made by
prepending a fixed leg to the recursive answers. -/
def insert (x t : Nat) : List Nat → List Ordering × Nat
  | [] => ([(t,[x])], 1)
  | y::ys =>
    let u := insert x (t+1) ys
    ((t,x::y::ys) :: u.1.map (fun v => (v.1,y::v.2)), u.2 + 1 + u.1.length)

theorem insert_result (x t : Nat) (xs : List Nat) : (insert x t xs).1 = place x t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih => simp only [insert, ih, place]

theorem insert_le (x t : Nat) (xs : List Nat) :
    (insert x t xs).2 ≤ (xs.length+1)^2 := by
  induction xs generalizing t with
  | nil => simp [insert]
  | cons y ys ih =>
    simp only [insert, insert_result, place_length, List.length_cons, Nat.pow_two, Nat.mul_succ,
      Nat.succ_mul] at *
    specialize ih (t+1)
    omega

/-- Enumerate the legs and compute the inversion count. -/
def arrange : List Nat → List Ordering × Nat
  | [] => ([(0,[])], 1)
  | x::xs =>
    let prev := arrange xs
    let next := meterMap (fun u => insert x u.1 u.2) prev.1
    let flat := next.1.flatten
    (flat, prev.2 + next.2 + flat.length)

theorem arrange_result (xs : List Nat) : (arrange xs).1 = orders xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [arrange, meterMap_result, ih, insert_result, orders, List.flatMap_def]

private theorem step_bound (m : Nat) :
    m^2 + m^2 + m ≤ m * (m+1)^2 := by
  rw [Nat.pow_two, Nat.pow_two, Nat.mul_succ, Nat.succ_mul m m, Nat.mul_add, Nat.mul_add, Nat.mul_succ]
  omega

theorem arrange_le (xs : List Nat) : (arrange xs).2 ≤ fact xs.length * (xs.length+1)^2 := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have ht := meterMap_le (fun u : Ordering => insert x u.1 u.2)
      (orders xs) ((xs.length+1)^2) (fun u hu => by
        have h := insert_le x u.1 u.2
        rwa [(ordered hu).length_eq] at h)
    rw [orders_length] at ht
    have hl : ((meterMap (fun u : Ordering => insert x u.1 u.2) (orders xs)).1.flatten).length =
        fact (xs.length+1) := by
      simpa only [arrange, arrange_result xs, List.length_cons] using
        (congrArg List.length (arrange_result (x::xs))).trans (orders_length _)
    rw [arrange]
    dsimp only
    rw [arrange_result, hl, List.length_cons]
    apply Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add ih ht) _)
    rw [show fact (xs.length+1) = (xs.length+1)*fact xs.length by rfl, Nat.mul_comm (xs.length+1) (fact xs.length), ← Nat.mul_add,
      ← Nat.mul_add, Nat.mul_assoc (fact xs.length)]
    exact Nat.mul_le_mul_left _ (step_bound _)

/-- Include reading the legs, then reading and zipping the arms once for
each permuted list. -/
def enumerate (a : Axis) : List (Nat × Axis) × Nat :=
  let u := arrange (a.map Prod.snd)
  (u.1.map (fun v => (v.1, (a.map Prod.fst).zip v.2)),
    a.length + u.2 + u.1.length * (2*a.length+1))

theorem enumerate_result (a : Axis) : (enumerate a).1 = plans a := by
  simp only [enumerate, arrange_result, plans]

def axisCost (k : Nat) := k + (k+1)^2 + (2*k+1)

theorem enumerate_le (a : Axis) {k : Nat} (h : a.length ≤ k) :
    (enumerate a).2 ≤ fact a.length * axisCost k := by
  have ht := arrange_le (a.map Prod.snd)
  rw [List.length_map] at ht
  simp only [enumerate, arrange_result, orders_length, List.length_map, axisCost, Nat.mul_add]
  have h₁ := Nat.le_trans h (Nat.le_mul_of_pos_left _ (fact_pos a.length))
  have h₂ := Nat.le_trans ht (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 2))
  have h₃ := Nat.mul_le_mul_left (fact a.length) (show 2*a.length+1 ≤ 2*k+1 by omega)
  simp only [Nat.mul_add] at h₃
  omega

/-- Emit each pair and concatenate the resulting rows. -/
def cross {α β : Type} (xs : List α) (ys : List β) : List (α × β) × Nat :=
  let zs := pairs xs ys
  (zs, xs.length + 2*zs.length)

theorem cross_le {α β : Type} (xs : List α) (ys : List β) (hy : 0 < ys.length) :
    (cross xs ys).2 ≤ xs.length * ys.length * 3 := by
  simp only [cross, pairs_length]
  have := Nat.le_mul_of_pos_right xs.length hy
  omega

def triples (a b c : Axis) : List PlanTriple × Nat :=
  let x := enumerate a
  let y := enumerate b
  let z := enumerate c
  let yz := cross y.1 z.1
  let xyz := cross x.1 yz.1
  (xyz.1, x.2 + y.2 + z.2 + yz.2 + xyz.2)

theorem triples_result (a b c : Axis) :
    (triples a b c).1 = pairs (plans a) (pairs (plans b) (plans c)) := by
  simp only [triples, cross, enumerate_result]

theorem triples_le (a b c : Axis) {k : Nat}
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    (triples a b c).2 ≤ fact a.length * fact b.length * fact c.length *
      (axisCost k + axisCost k + axisCost k + 3 + 3) := by
  have apa := fact_pos a.length
  have apb := fact_pos b.length
  have apc := fact_pos c.length
  have h₁ := Nat.le_trans (Nat.le_mul_of_pos_right (fact a.length) apb)
    (Nat.le_mul_of_pos_right _ apc)
  have h₂ := Nat.le_trans (Nat.le_mul_of_pos_left (fact b.length) apa)
    (Nat.le_mul_of_pos_right _ apc)
  have h₃ := Nat.le_mul_of_pos_left (fact c.length) (Nat.mul_pos apa apb)
  have h₄ := Nat.le_mul_of_pos_left (fact b.length * fact c.length) apa
  rw [← Nat.mul_assoc] at h₄
  have hbc := cross_le (plans b) (plans c) (by rw [plans_length]; exact apc)
  have habc := cross_le (plans a) (pairs (plans b) (plans c)) (by
    rw [pairs_length, plans_length, plans_length]
    exact Nat.mul_pos apb apc)
  simp only [plans_length, pairs_length, ← Nat.mul_assoc] at hbc habc
  simp only [triples, enumerate_result, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_trans (enumerate_le a ha) (Nat.mul_le_mul_right _ h₁))
    (Nat.le_trans (enumerate_le b hb) (Nat.mul_le_mul_right _ h₂)))
    (Nat.le_trans (enumerate_le c hc) (Nat.mul_le_mul_right _ h₃)))
    (Nat.le_trans hbc (Nat.mul_le_mul_right _ h₄))) habc

/-- The setup charge counts column coefficients and descriptor visits,
including intermediate block pairs, and one traversal of the coordinate
lists per right-hand side. Quantities are charged in word operations. -/
def compileCost (d e f : Nat) : Nat :=
  let s := d+e+f
  let m := 2*s
  let N := (system d e f).length
  (N+1)*(m+8) + 3*(e*f) + 4*s + m*(2*s+3) + 1

def maxCompile (k : Nat) :=
  (8*k^3+3*k+1)*(6*k+8) + 3*(k*k) + 4*(3*k) + (6*k)*(6*k+3) + 1

theorem compile_le (d e f k : Nat) (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) :
    compileCost d e f ≤ maxCompile k := by
  have hs : d+e+f ≤ 3*k := by omega
  have hm : 2*(d+e+f) ≤ 6*k := by omega
  have hc := StateBound.column_count d e f k hd he hf
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add_right hc 1) (Nat.add_le_add_right hm 8))
    (Nat.mul_le_mul_left 3 (Nat.mul_le_mul he hf))) (Nat.mul_le_mul_left 4 hs))
    (Nat.mul_le_mul hm (Nat.add_le_add_right hm 3))) 1

def budget (k : Nat) := axisCost k + axisCost k + axisCost k + 3 + 3 + maxCompile k

def setup (a b c : Axis) : Nat :=
  (triples a b c).2 + (triples a b c).1.length * compileCost a.length b.length c.length

theorem setup_plans (a b c : Axis) {k : Nat}
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    setup a b c ≤ fact a.length * fact b.length * fact c.length * budget k := by
  rw [setup, triples_result, triple_count]
  apply Nat.le_trans (Nat.add_le_add (triples_le a b c ha hb hc)
    (Nat.mul_le_mul_left _ (compile_le _ _ _ _ ha hb hc)))
  rw [← Nat.mul_add]
  exact Nat.le_refl _

theorem setup_le (a b c : Axis) {k : Nat} (hk : 0 < k)
    (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    setup a b c ≤ k^(3*k) * budget k := by
  apply Nat.le_trans (setup_plans a b c ha hb hc)
  exact Nat.mul_le_mul_right _ (StateBound.factorial_bound _ _ _ k hk ha hb hc)

def doubles (a b : Axis) : List PlanPair × Nat :=
  let x := enumerate a
  let y := enumerate b
  let xy := cross x.1 y.1
  (xy.1, x.2 + y.2 + xy.2)

theorem doubles_result (a b : Axis) : (doubles a b).1 = pairs (plans a) (plans b) := by
  simp only [doubles, cross, enumerate_result]

def hookSetup (a b : Axis) : Nat :=
  (doubles a b).2 + (doubles a b).1.length * compileCost a.length b.length 1

theorem hookSetup_plans (a b : Axis) {k : Nat} (hk : 0 < k)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    hookSetup a b ≤ fact a.length * fact b.length * budget k := by
  have hpair := cross_le (plans a) (plans b) (by rw [plans_length]; exact fact_pos b.length)
  rw [plans_length, plans_length] at hpair
  have h₁ := Nat.le_trans (enumerate_le a ha)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (fact_pos b.length)))
  have h₂ := Nat.le_trans (enumerate_le b hb)
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (fact_pos a.length)))
  rw [hookSetup, doubles_result, pairs_length, plans_length, plans_length]
  simp only [doubles, enumerate_result]
  apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) hpair)
    (Nat.mul_le_mul_left _ (compile_le _ _ _ _ ha hb hk)))
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by unfold budget; omega)

theorem hookSetup_le (a b : Axis) {k : Nat} (hk : 0 < k)
    (ha : a.length ≤ k) (hb : b.length ≤ k) :
    hookSetup a b ≤ k^(3*k) * budget k := by
  have hf := StateBound.factorial_bound _ _ 1 k hk ha hb hk
  rw [show fact 1 = 1 by rfl, Nat.mul_one] at hf
  apply Nat.le_trans (hookSetup_plans a b hk ha hb)
  exact Nat.mul_le_mul_right _ hf

end HookLean.PlanWork
