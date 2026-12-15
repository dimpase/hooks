import HookLean.LaneHooks
import HookLean.SparseText
import HookLean.SparseTree

/-!
# The calculator's pure command-line entry point

The executable only prints the resulting line or reports an input
error. The partition checks and all three algorithms are in this file.
-/

namespace HookLean.Sparse
open Paired

theorem Lanes.single_eq_vector (a b c : Axis) :
    Lanes.single a b c = Sparse.single a b c := by
  rw [Lanes.single_eq, Sparse.single_eq]

theorem Lanes.hooks_eq_vector (a b : Axis) : Lanes.hooks a b = Sparse.hooks a b := by
  rw [Lanes.hooks_eq, Sparse.hooks_eq]

namespace Calculator

def one (tree : Bool) (s t u : String) : Option String := do
  let a ← parse s
  let b ← parse t
  let c ← parse u
  guard (size a == size b && size a == size c)
  let v := if tree then balanced a b c else Lanes.single a b c
  return v.repr

def listText (xs : List Int) :=
  "[" ++ String.intercalate ", " (xs.map Int.repr) ++ "]"

def all (s t : String) : Option String := do
  let a ← parse s
  let b ← parse t
  guard (size a == size b)
  return listText (Lanes.hooks a b)

def command : List String → Option String
  | [s,t] => all s t
  | [s,t,u] => one false s t u
  | ["--tree",s,t,u] => one true s t u
  | _ => none

/-- Arguments for the two single-coefficient modes. -/
def triple (tree : Bool) (s t u : String) :=
  if tree then ["--tree",s,t,u] else [s,t,u]

theorem command_triple (tree : Bool) (s t u : String) :
    command (triple tree s t u) = one tree s t u := by
  cases tree <;> rfl

theorem command_pair (s t : String) : command [s,t] = all s t := rfl

end Calculator
end HookLean.Sparse
