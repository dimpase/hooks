import HookLean.Paired

/-!
# One ordered list for the full signed hook formula

Each pair of determinant terms contributes an entire row at once. Combine
rows by elementwise addition with the permutation sign. The implementation
only walks each row sequentially and never performs a scan for a single leg.
-/

namespace HookLean.Paired
open Carry

abbrev PlanPair := (Nat × Axis) × (Nat × Axis)

def addRow (n : Nat) (p : PlanPair) (acc : List Int) : List Int :=
  let s := (-1 : Int) ^ (p.1.1 + p.2.1)
  List.zipWith (fun x y => s * x + y) (hooks p.1.2 p.2.2 n) acc

def batch (ps : List PlanPair) (n : Nat) : List Int :=
  ps.foldr (addRow n) (List.replicate n 0)

def allHooks (a b : Axis) (n : Nat) : List Int :=
  batch (pairs (plans a) (plans b)) n

def term (n t : Nat) (p : PlanPair) :=
  (-1 : Int) ^ (p.1.1 + p.2.1) * contribution p.1.2 p.2.2 (hook n t) n

private theorem zip_add (s : Int) (f g : Nat → Int) (xs : List Nat) :
    List.zipWith (fun x y => s * x + y) (xs.map f) (xs.map g) =
      xs.map (fun t => s * f t + g t) := by
  induction xs <;> simp_all

theorem batch_correct (ps : List PlanPair) (n : Nat) (hn : n ≠ 0)
    (h : ∀ p ∈ ps, size p.1.2 = n ∧ size p.2.2 = n) :
    batch ps n = (List.range n).map (fun t => (ps.map (term n t)).sum) := by
  induction ps with
  | nil => simp [batch, List.map_const']
  | cons p ps ih =>
    obtain ⟨ha,hb⟩ := h p (by simp)
    have e := ih (fun q hq => h q (by simp [hq]))
    change addRow n p (batch ps n) = _
    rw [addRow, hooks_correct _ _ _ hn ha hb, e]
    simp only [List.map_cons, List.sum_cons, term]
    apply zip_add

private theorem singleton_pairs {α β γ : Type} (xs : List α) (ys : List β) (z : γ) :
    pairs xs (pairs ys [z]) = (pairs xs ys).map (fun p => (p.1,p.2,z)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.flatMap_cons, ih, List.map_append]
    congr 1
    clear ih
    induction ys <;> simp_all

theorem hook_term (a b : Axis) (n t : Nat) :
    signedFormula a b (hook n t) n =
      ((pairs (plans a) (plans b)).map (term n t)).sum := by
  have eq : plans (hook n t) = [(0,hook n t)] := rfl
  unfold signedFormula sumPlans
  rw [eq, singleton_pairs, List.map_map]
  rfl

/-- The full list after summing over all d! e! pairs. -/
theorem allHooks_correct (a b : Axis) (n : Nat) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n) :
    allHooks a b n = (List.range n).map (fun t => signedFormula a b (hook n t) n) := by
  simp only [allHooks, hook_term]
  apply batch_correct _ _ hn
  intro p hp
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨(plan_size hx).trans ha, (plan_size hy).trans hb⟩

/-- Number of parent tables in the shared binary trees, summed over plans. -/
def allParents (a b : Axis) (n : Nat) : Nat :=
  ((pairs (plans a) (plans b)).map fun p =>
    parentCount (system p.1.2.length p.2.2.length 1)
      (rhs p.1.2 p.2.2 (hook n 0)) (lastRow p.1.2 p.2.2) (n.log2+1)).sum

theorem allParents_eq (a b : Axis) (n : Nat) :
    allParents a b n = fact a.length * fact b.length * (2^(n.log2+1)-1) := by
  unfold allParents
  have h (d : Nat) (A : List (Column d)) (rhs : Vec d) (r : Fin d) :
      parentCount A rhs r (n.log2+1) = 2^(n.log2+1)-1 := by
    have := parentCount_exact A rhs r (n.log2+1); omega
  simp only [h, List.map_const', List.sum_replicate_nat, pairs_length, plans_length]

theorem allParents_lt (a b : Axis) {n : Nat} (hn : n ≠ 0) :
    allParents a b n < fact a.length * fact b.length * (2*n) := by
  rw [allParents_eq]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.mul_pos (fact_pos _) (fact_pos _))
  have := Nat.log2_self_le hn
  rw [Nat.pow_succ]
  omega

end HookLean.Paired
