import HookMathlib.DoubleBridge
import HookMathlib.DoubleMove
import HookMathlib.Square

/-!
# Strict maximality of the central rank-two flow count

The three weight coordinates have common parity. Symmetric chains
compare even triples strictly with zero and odd triples weakly with
`(1,1,1)`. The two exact central counts thus give Proposition 9.1.
-/

namespace HookLean.Young
open Double

/-- Reduce the comparison of all weights to the two central weights. -/
theorem strict_flow_card_of_unit (j : ℕ) (δ : Side 2 → ℤ) (hδ : δ ≠ 0)
    (hu : Nat.card (Flow 2 j (squareDelta 1)) < Nat.card (Flow 2 j 0)) :
    Nat.card (Flow 2 j δ) < Nat.card (Flow 2 j 0) := by
  by_cases hb : balanced δ
  · have he : coordP δ ≠ 0 ∨ coordQ δ ≠ 0 ∨ coordS δ ≠ 0 := by
      by_contra! h
      apply hδ
      exact coord_injective hb (by unfold balanced; decide) h.1 h.2.1 h.2.2
    have hpar : (coordP δ % 2 = 0 ∧ coordQ δ % 2 = 0 ∧ coordS δ % 2 = 0) ∨
        (coordP δ % 2 = 1 ∧ coordQ δ % 2 = 1 ∧ coordS δ % 2 = 1) := by
      unfold balanced at hb
      unfold coordP coordQ coordS
      omega
    rcases hpar with h | h
    · rw [Nat.card_congr (cubeEquiv j hb),
        Nat.card_congr (cubeEquiv (δ := 0) j (by unfold balanced; decide))]
      exact Cube.even_lt h.1 h.2.1 h.2.2 he
    · apply lt_of_le_of_lt _ hu
      rw [Nat.card_congr (cubeEquiv j hb),
        Nat.card_congr (cubeEquiv (δ := squareDelta 1) j (by unfold balanced; decide))]
      exact Cube.odd_le h.1 h.2.1 h.2.2
  · have hempty : IsEmpty (Flow 2 j δ) := ⟨fun F => hb (balanced_of_flow F)⟩
    rw [Nat.card_of_isEmpty]
    exact (Nat.zero_le _).trans_lt hu

/-- **Proposition 9.1**. Every nonzero excess has strictly fewer rank-two flows. -/
theorem strict_flow_card (j : ℕ) (δ : Side 2 → ℤ) (hδ : δ ≠ 0) :
    Nat.card (Flow 2 j δ) < Extremal.Q j := by
  rw [← zero_flow_card]
  exact strict_flow_card_of_unit j δ hδ (by rw [zero_flow_card]; exact unit_flow_lt j)

theorem flow_card_le (j : ℕ) (δ : Side 2 → ℤ) :
    Nat.card (Flow 2 j δ) ≤ Extremal.Q j := by
  by_cases hδ : δ = 0
  · rw [hδ, zero_flow_card]
  · exact (strict_flow_card j δ hδ).le

theorem flow_card_eq_iff (j : ℕ) (δ : Side 2 → ℤ) :
    Nat.card (Flow 2 j δ) = Extremal.Q j ↔ δ = 0 := by
  constructor
  · intro h
    exact by_contra fun hδ => (strict_flow_card j δ hδ).ne h
  · rintro rfl
    exact zero_flow_card j

end HookLean.Young
