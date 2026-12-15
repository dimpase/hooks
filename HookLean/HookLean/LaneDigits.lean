import HookLean.LaneClose

/-!
# Packed computation of one coefficient
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat}

def run (A : List (Column m)) (b : Vec m) (z : Vector Nat m) : Nat → States z.get
  | 0 => initial z.get
  | j+1 =>
    let T := run A b z j
    let scanned := columns (program (clip_le z.get (residual b j)) (active A j) zero)
      (digitWord z.get b j) T
    extract b j scanned

def digits (A : List (Column m)) (b : Vec m) (j : Nat) :=
  run A b (layout A b) j

theorem digits_agree (A : List (Column m)) (b : Vec m) (j : Nat) :
    Agrees (clip (layout A b).get (residual b j)).get (digits A b j) (table A b j) := by
  unfold digits
  induction j with
  | zero => exact initial_agrees _ _
  | succ j ih =>
    rw [run]
    exact extract_agrees (fun _ => Nat.div_le_self _ _) (fun _ => pick_inside)
      (fun w hw => columns_agree (clip_le _ _) b j _ zero ih _ hw (pick_needed b w _ j))

theorem digits_zero (A : List (Column m)) (b : Vec m) (j : Nat) :
    atZero (digits A b j) = table A b j zero :=
  digits_agree A b j zero (zero_inside _) _

open Paired

def contribution (a b c : Axis) (n : Nat) : Int :=
  phase a b c * atZero (digits (system a.length b.length c.length) (rhs a b c) (n.log2+1))

theorem contribution_eq (a b c : Axis) (n : Nat) :
    contribution a b c n = Paired.contribution a b c n := by
  rw [contribution, digits_zero, Paired.contribution]

def single (a b c : Axis) : Int :=
  let n := size a
  sumPlans a b c (fun x y z => contribution x y z n)

theorem single_eq (a b c : Axis) :
    single a b c = signedFormula a b c (size a) := by
  simp only [single, contribution_eq, signedFormula]

end HookLean.Sparse.Lanes
