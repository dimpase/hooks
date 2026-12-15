import HookLean.Paired

/-!
# A ray of Frobenius coordinates

A sufficiently late starting point permits natural intercepts and slopes,
even for a coordinate whose formula had a negative constant term.
-/

namespace HookLean.Growth

/-- The intercept and slope of one coordinate. -/
abbrev Ray := Nat × Nat

/-- Each diagonal box has one affine arm and one affine leg. -/
abbrev Path := List (Ray × Ray)

def eval (p : Path) (t : Nat) : Paired.Axis :=
  p.map fun x => (x.1.1 + t*x.1.2, x.2.1 + t*x.2.2)

def shift (p : Path) (s : Nat) : Path :=
  p.map fun x => ((x.1.1 + s*x.1.2, x.1.2), (x.2.1 + s*x.2.2, x.2.2))

theorem eval_shift (p : Path) (s t : Nat) : eval (shift p s) t = eval p (s+t) := by
  simp [shift, eval, Nat.add_mul, Nat.add_assoc]

end HookLean.Growth
