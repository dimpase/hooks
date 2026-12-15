import HookLean.SparseMap
import HookLean.Carry

/-!
# Sparse column updates with a residual target bound

A table key is an immutable vector of row sums. The partial totals
only increase while processing a digit, so a state beyond a target in
even one coordinate can be discarded immediately. The induction
invariant below only specifies entries inside the remaining box.
-/

namespace HookLean.Sparse
open Carry Std

abbrev Key (m : Nat) := Vector Nat m

variable {m : Nat}

scoped instance : Hashable (Vector Nat m) := ⟨fun v => hash v.toArray⟩

abbrev States (m : Nat) := Counts (Key m)

def value (T : States m) (w : Vec m) := T.getD (Vector.ofFn w) 0

def Inside (cap w : Vec m) : Prop := ∀ i, w i ≤ cap i

def Agrees (cap : Vec m) (T : States m) (W : Table m) : Prop :=
  ∀ w, Inside cap w → value T w = W w

theorem key_eq (x : Key m) (w : Vec m) :
    x = Vector.ofFn w ↔ ∀ i : Fin m, x[i.val] = w i := by
  constructor
  · intro h i
    rw [h, Vector.getElem_ofFn]
  · intro h
    exact Vector.ext fun i hi => by rw [Vector.getElem_ofFn, h ⟨i,hi⟩]

theorem ofFn_eq (u w : Vec m) : Vector.ofFn u = Vector.ofFn w ↔ ∀ i, u i = w i := by
  simp only [key_eq, Vector.getElem_ofFn]

def initial (m : Nat) : States m :=
  (∅ : States m).insert (Vector.ofFn zero) 1

theorem initial_agrees (cap : Vec m) : Agrees cap (initial m) start := by
  intro w _
  simp only [initial, value, HashMap.getD_insert, HashMap.getD_empty, beq_iff_eq,
    ofFn_eq, zero, start, eq_comm (a := (0 : Nat))]

/-- Add a column to the partial totals and test against the target. -/
def shift (cap v x : Key m) : Option (Key m) :=
  let y := Vector.zipWith (· + ·) x v
  if ∀ i : Fin m, y[i.val] ≤ cap[i.val] then some y else none

theorem shift_eq (cap v w : Vec m) (x : Key m) (hw : Inside cap w) :
    shift (Vector.ofFn cap) (Vector.ofFn v) x = some (Vector.ofFn w) ↔
      ∀ i : Fin m, x[i.val] + v i = w i := by
  simp only [shift, Vector.getElem_zipWith, Vector.getElem_ofFn]
  split
  · simp only [Option.some.injEq, key_eq, Vector.getElem_zipWith, Vector.getElem_ofFn]
  · next hn =>
    exact iff_of_false (by simp) (fun h => hn fun i => Nat.le_trans (Nat.le_of_eq (h i)) (hw i))

/-- A column that alone exceeds the residual target has no effect. -/
def step (cap : Key m) (v : Column m) (T : States m) : States m :=
  let u := Vector.ofFn v.coeff
  if ∀ i : Fin m, u[i.val] ≤ cap[i.val] then transport (shift cap u) v.sign T T else T

theorem step_value (cap : Vec m) (v : Column m) (T : States m)
    (w : Vec m) (hw : Inside cap w) :
    value (step (Vector.ofFn cap) v T) w = update 1 v (value T) w := by
  simp only [step, update, Nat.one_mul, Vector.getElem_ofFn]
  by_cases hv : ∀ i, v.coeff i ≤ w i
  · have hc : ∀ i, v.coeff i ≤ cap i := fun i => Nat.le_trans (hv i) (hw i)
    rw [ite_eq_left hc, ite_eq_left hv]
    apply transport_hit
    intro x
    rw [shift_eq _ _ _ _ hw, key_eq]
    exact forall_congr' fun i => by have := hv i; omega
  · rw [ite_eq_right hv, Int.add_zero]
    split
    · unfold value
      apply transport_miss
      intro x h
      have he := (shift_eq _ _ _ _ hw).mp h
      exact hv fun i => by have := he i; omega
    · rfl

theorem step_agrees {cap : Vec m} {T : States m} {W : Table m} (v : Column m)
    (h : Agrees cap T W) :
    Agrees cap (step (Vector.ofFn cap) v T) (update 1 v W) := by
  intro w hw
  rw [step_value _ _ _ _ hw, update, update, h _ hw]
  split
  · rw [h _ (fun i => Nat.le_trans (Nat.sub_le _ _) (hw i))]
  · rfl

def columns (cap : Vec m) (A : List (Column m)) (T : States m) :=
  A.foldr (step (Vector.ofFn cap)) T

theorem columns_agree {cap : Vec m} {T : States m} {W : Table m} (A : List (Column m))
    (h : Agrees cap T W) : Agrees cap (columns cap A T) (scan 1 A W) := by
  induction A with
  | nil => exact h
  | cons v vs ih => exact step_agrees v ih

end HookLean.Sparse
