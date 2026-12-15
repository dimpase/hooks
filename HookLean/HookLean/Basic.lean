import Std

/-! Weighted multi-indices in cycle-multiplicity coordinates. -/

namespace HookLean

/-- For equal length lists, the dot product of the weights and exponents. -/
def wt : List Nat → List Nat → Nat
  | w :: ws, a :: as => w*a + wt ws as
  | _, _ => 0

/-- The weight of variable number i (starting at 1) is i. -/
def weights (n : Nat) : List Nat := (List.range n).map (· + 1)

@[simp] theorem weights_length (n : Nat) : (weights n).length = n := by
  simp [weights]

theorem weights_pos (n : Nat) : ∀ w ∈ weights n, 0 < w := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
  omega

end HookLean
