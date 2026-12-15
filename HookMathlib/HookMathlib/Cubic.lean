import HookMathlib.CubicForced
import HookMathlib.RestrictionLR

/-!
# Littlewood–Richardson coefficient in Proposition A.2

Read the number of zeroes in row 2 (using zero-based indices).
The constructed inverse is the unique tableau with those row counts.
-/

noncomputable section
namespace HookLean.Appendix
open YoungDiagram TauCeti

/-- The s+1 possible fillings of γ/α of content α. -/
def cubicEquiv (s : ℕ) (hs : 0 < s) :
    LRTableau (ofPartition (cubicAlpha s hs)) (ofPartition (cubicGamma s hs))
      (ofPartition (cubicAlpha s hs)) ≃ Fin (s+1) where
  toFun T := ⟨T.val.rowCount 2 0,Nat.lt_succ_of_le (Cubic.top (valid_counts T)).1⟩
  invFun j := (Cubic.valid hs (Nat.le_of_lt_succ j.isLt)).tableau
  left_inv T := by
    apply tableau_ext
    intro i k
    rw [Valid.tableau_counts]
    exact (Cubic.forced (valid_counts T) i k).symm
  right_inv j := by
    apply Fin.ext
    simp [Valid.tableau_counts, Cubic.counts, Cubic.point]

theorem cubic_lr (s : ℕ) (hs : 0 < s) :
    Young.lr (cubicGamma s hs) (cubicAlpha s hs) (cubicAlpha s hs) = s+1 := by
  rw [Young.lr, Nat.card_congr (cubicEquiv s hs), Nat.card_fin]

end HookLean.Appendix
