import HookMathlib.Quartic

/-!
# A self-conjugate family attaining the quartic

The four successive extension gaps are equal. The theorem below
includes m = 0, where the shape is the 2 by 2 square.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {a m : ℕ}

private theorem witness_card (m : ℕ) : (stairEnds 2 m).size = 6*m+4 := by
  rw [stairEnds_size]
  omega

/-- The partition λ_m in Proposition 1.6. -/
def fourEqual (m : ℕ) := (stairEnds 2 m).shape (witness_card m)

@[simp] theorem rank_fourEqual (m : ℕ) : rank (fourEqual m) = 2 := Ends.rank_shape ..

theorem fourEqual_gap (m : ℕ) (p : Side 2) : gap (ofPartition (fourEqual m)) p = m := by
  rw [fourEqual, Ends.of_shape, stairEnds_gap]

theorem fourEqual_rows (m : ℕ) :
    (ofPartition (fourEqual m)).rowLens = Extremal.double (2*m+2) (m+2) m m := by
  have h : gapList (fourEqual m) = fun _ => m := funext (fourEqual_gap m)
  have he := doubleEnds_inverse (rank_fourEqual m)
  rw [h] at he
  rw [← he, doubleEnds_rows, ← two_mul]

theorem fourEqual_conjugate (m : ℕ) : (fourEqual m).conjugate = fourEqual m := by
  have he := congrArg ofPartition (staircase_conjugate 2 m)
  rw [ofPartition_conjugate, staircase, Ends.of_shape] at he
  apply ofPartition_injective
  rw [ofPartition_conjugate, fourEqual, Ends.of_shape]
  exact he

theorem fourEqual_quartic (ha : a ≤ 2*m) :
    kronecker (fourEqual m) (fourEqual m) (hookPartition (6*m+4) a (by omega)) =
      Extremal.Q a :=
  separated_quartic _ ⟨rank_fourEqual m,fun p => by rw [fourEqual_gap]; omega⟩

end HookLean.Young
