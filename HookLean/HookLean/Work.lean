import HookLean.Sweep

/-!
# Work of the cached interpolation

An instrumented copy of the finite table algorithm charges one call per
initial sample and counts differences using the triangle's own counter.
The result table is exactly the one produced by the uninstrumented sweep.
The counters exclude the cost of evaluating the sampling function and
the implementation costs of table lookups, insertions and integer storage.
-/

namespace HookLean.Work

/-- Cache each result and sum the associated charges. -/
def cache (d : List Point) (f : Point → Int × Nat) : Table × Nat :=
  d.foldr (fun x acc =>
    let v := f x
    (acc.1.insert x v.1, v.2 + acc.2)) (∅, 0)

theorem cache_table (d : List Point) (f : Point → Int × Nat) :
    (cache d f).1 = tabulate d (fun x => (f x).1) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    change (cache d f).1.insert x (f x).1 = (tabulate d _).insert _ _
    rw [ih]

theorem cache_charges (d : List Point) (f : Point → Int × Nat) :
    (cache d f).2 = (d.map (fun x => (f x).2)).sum := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    change (f x).2 + (cache d f).2 = _
    rw [ih, List.map_cons, List.sum_cons]

/-- Run a single triangle but keep its subtraction counter. -/
def axisCount (i : Nat) (F : Values) (x : Point) : Int × Nat :=
  match x[i]? with
  | none => (F x, 0)
  | some k => triangle k (samples k (fun t => F (x.set i t)) 0)

def price (i : Nat) (x : Point) : Nat :=
  match x[i]? with
  | none => 0
  | some k => k*(k+1)/2

theorem axis_value (i : Nat) (F : Values) (x : Point) :
    (axisCount i F x).1 = axis i F x := by
  unfold axisCount axis
  cases x[i]? <;> rfl

theorem axis_subtractions (i : Nat) (F : Values) (x : Point) :
    (axisCount i F x).2 = price i x := by
  unfold axisCount price
  cases x[i]? with
  | none => rfl
  | some k => exact triangle_subtractions k _ 0

/-- One cache construction with the exact number of subtractions. -/
theorem pass_spec (d : List Point) (i : Nat) (F : Values) :
    cache d (axisCount i F) = (tabulate d (axis i F), (d.map (price i)).sum) := by
  apply Prod.ext
  · simp only [cache_table, axis_value]
  · simp only [cache_charges, axis_subtractions]

structure Profile where
  table : Table
  calls : Nat
  subs : Nat

/-- Initial calls are charged only in the base case. Every subsequent
pass reuses the previous map and records the triangle charges. -/
def run (d : List Point) (F : Values) (i : Nat) : Nat → Profile
  | 0 =>
    let base := cache d (fun x => (F x, 1))
    ⟨base.1, base.2, 0⟩
  | r+1 =>
    let prev := run d F (i+1) r
    let next := cache d (axisCount i (read prev.table))
    ⟨next.1, prev.calls, next.2 + prev.subs⟩

/-- Subtractions associated with a single key across r passes. -/
def pointCost (x : Point) (i : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => price i x + pointCost x (i+1) r

private theorem sum_add (d : List Point) (f g : Point → Nat) :
    (d.map (fun x => f x + g x)).sum = (d.map f).sum + (d.map g).sum := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-- Exact value, number of oracle calls, and number of adjacent differences. -/
theorem run_spec (d : List Point) (F : Values) (i r : Nat) :
    run d F i r = ⟨sweep d F i r, d.length, (d.map (fun x => pointCost x i r)).sum⟩ := by
  induction r generalizing i with
  | zero =>
    have one : (d.map (fun _ => 1 : Point → Nat)).sum = d.length := by
      induction d with
      | nil => rfl
      | cons x d ih => simp [ih, Nat.add_comm]
    have zero : (d.map (fun _ => 0 : Point → Nat)).sum = 0 := by
      clear one
      induction d <;> simp_all
    simp only [run, cache_table, cache_charges, pointCost, one, zero, sweep]
  | succ r ih =>
    simp only [run, ih, pass_spec, pointCost, sum_add, sweep]


/-- The sum of all remaining orders bounds the cost more tightly than
charging the maximum order independently to every axis. -/
private theorem double_pointCost_le {n : Nat} {x : Point} (hx : x ∈ Grid.points n)
    (i r : Nat) : 2 * pointCost x i r ≤ (x.drop i).sum * (n+1) := by
  induction r generalizing i with
  | zero => simp [pointCost]
  | succ r ih =>
    rw [pointCost, Nat.mul_add]
    have rest := ih (i+1)
    by_cases h : i < x.length
    · have hk := Grid.coord_le hx (List.getElem_mem h)
      have front : 2 * price i x ≤ x[i] * (n+1) := by
        rw [price, List.getElem?_eq_getElem h]
        exact Nat.le_trans (Nat.mul_div_le _ 2)
          (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk))
      rw [List.drop_eq_getElem_cons h, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add front rest
    · have h₁ : x[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
      have h₂ : x.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      have h₃ : x.drop (i+1) = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp only [price, h₁, h₂, h₃, List.sum_nil, Nat.zero_mul] at rest ⊢
      omega

/-- All n axes together cost at most n(n+1)/2 subtractions per point
since the sum of coordinates is at most its weight. -/
theorem pointCost_le {n : Nat} {x : Point} (hx : x ∈ Grid.points n) :
    pointCost x 0 n ≤ n*(n+1)/2 := by
  have h := double_pointCost_le hx 0 n
  rw [List.drop_zero] at h
  obtain ⟨hl, hw⟩ := Grid.mem_points.mp hx
  have hs := Nat.le_trans (Grid.sum_le_wt (weights_pos n) (by simpa using hl)) hw
  have := Nat.le_trans h (Nat.mul_le_mul_right _ hs)
  omega

private theorem sum_bounded (d : List Point) (f : Point → Nat) (B : Nat)
    (h : ∀ x ∈ d, f x ≤ B) : (d.map f).sum ≤ d.length * B := by
  induction d with
  | nil => simp
  | cons x d ih =>
    have front := h x (by simp)
    have rest := ih (fun y hy => h y (by simp [hy]))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- The number of samples is bounded by the grid cardinality bound. -/
theorem calls_le (n : Nat) (F : Values) :
    (run (Grid.points n) F 0 n).calls ≤ (n+1) * Grid.p n := by
  rw [run_spec]
  exact Grid.length_points_le n

/-- Number of scalar subtractions for a full character row. -/
theorem subs_le (n : Nat) (F : Values) :
    (run (Grid.points n) F 0 n).subs ≤ (n+1) * Grid.p n * (n*(n+1)/2) := by
  rw [run_spec]
  exact Nat.le_trans
    (sum_bounded (Grid.points n) (fun x => pointCost x 0 n) _ (fun _ hx => pointCost_le hx))
    (Nat.mul_le_mul_right _ (Grid.length_points_le n))

/-- Erasing the counters recovers the actual cached table. -/
theorem run_table (n : Nat) (F : Values) :
    (run (Grid.points n) F 0 n).table = sweep (Grid.points n) F 0 n := by
  rw [run_spec]

end HookLean.Work

