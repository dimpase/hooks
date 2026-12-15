import HookLean.SparseShift
import HookLean.Paired

/-!
# Sparse carry tables on the residual target box

At digit j only incoming carries bounded by the target divided by
2^j can affect the final entry at zero. For one digit, a prescribed
successor has exactly one possible predecessor after the column scan.
-/

namespace HookLean.Sparse
open Carry Std

variable {m : Nat}

/-- Select one parity class and halve every coordinate. -/
def halve (d x : Key m) : Option (Key m) :=
  if ∀ i : Fin m, x[i.val]%2 = d[i.val] then some (x.map (·/2)) else none

def parity (b : Vec m) (j : Nat) := Vector.ofFn fun i => digit (b i) j

theorem halve_eq (b : Vec m) (j : Nat) (x : Key m) (w : Vec m) :
    halve (parity b j) x = some (Vector.ofFn w) ↔ x = Vector.ofFn (pick b j w) := by
  simp only [halve, parity, Vector.getElem_ofFn, key_eq, pick]
  split
  · next h =>
    simp only [Option.some.injEq, key_eq, Vector.getElem_map]
    apply forall_congr'
    intro i
    have hp : x[i.val]%2 = digit (b i) j := h i
    have ht : digit (b i) j < 2 := Nat.mod_lt _ (by decide)
    omega
  · next h =>
    refine iff_of_false (by simp) (fun he => h fun i => ?_)
    have ht : digit (b i) j < 2 := Nat.mod_lt _ (by decide)
    change x[i.val]%2 = digit (b i) j
    have hi := he i
    omega

def extract (b : Vec m) (j : Nat) (T : States m) : States m :=
  transport (halve (parity b j)) 1 T ∅

theorem extract_value (b : Vec m) (j : Nat) (T : States m) (w : Vec m) :
    value (extract b j T) w = value T (pick b j w) := by
  rw [extract, value, transport_hit _ _ _ _ _ _ (fun x => halve_eq b j x w),
    HashMap.getD_empty, Int.one_mul, Int.zero_add]
  rfl

def residual (b : Vec m) (j : Nat) : Vec m := fun i => b i / 2^j

theorem pick_inside {w b : Vec m} {j : Nat} (h : Inside (residual b (j+1)) w) :
    Inside (residual b j) (pick b j w) := by
  intro i
  have hi := h i
  unfold residual at *
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hi
  unfold pick digit
  omega

/-- Work only with the visited keys. The map does not enumerate the
ambient product of all possible carries. -/
def digits (A : List (Column m)) (b : Vec m) : Nat → States m
  | 0 => initial m
  | j+1 =>
    let T := digits A b j
    let scanned := columns (residual b j) (active A j) T
    extract b j scanned

theorem digits_agree (A : List (Column m)) (b : Vec m) (j : Nat) :
    Agrees (residual b j) (digits A b j) (table A b j) := by
  induction j with
  | zero => exact initial_agrees _
  | succ j ih =>
    intro w hw
    rw [digits, extract_value, table]
    exact columns_agree (active A j) ih _ (pick_inside hw)

/-- No assumptions on the coefficients, marks or size of the targets. -/
theorem digits_zero (A : List (Column m)) (b : Vec m) (j : Nat) :
    value (digits A b j) zero = table A b j zero :=
  digits_agree A b j zero (fun _ => Nat.zero_le _)

open Paired

def contribution (a b c : Axis) (n : Nat) : Int :=
  phase a b c * value (digits (system a.length b.length c.length) (rhs a b c) (n.log2+1)) zero

theorem contribution_eq (a b c : Axis) (n : Nat) :
    contribution a b c n = Paired.contribution a b c n := by
  rw [contribution, digits_zero, Paired.contribution]

/-- One sparse signed calculation, including all permutations. -/
def single (a b c : Axis) : Int :=
  let n := size a
  sumPlans a b c (fun x y z => contribution x y z n)

theorem single_eq (a b c : Axis) :
    single a b c = signedFormula a b c (size a) := by
  simp only [single, contribution_eq, signedFormula]

end HookLean.Sparse
