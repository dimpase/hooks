import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.Combinatorics.Young.Durfee

/-!
# The two-row shape

For `0 < s` and `2s ≤ n`, the Schur function of `(n-s,s)` is the
difference of the products of complete symmetric functions for subset
sizes `s` and `s-1`. This is the two-by-two Jacobi–Trudi determinant.
-/

noncomputable section
namespace HookLean.TwoRow

open TauCeti TauCeti.SymmetricFunction

/-- The partition `(n-s,s)`. -/
def shape (n s : ℕ) (hs : 0 < s) (h : 2*s ≤ n) : n.Partition where
  parts := {n-s, s}
  parts_pos := by
    intro i hi
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hi
    omega
  parts_sum := by simp; omega

variable {n s : ℕ} (hs : 0 < s) (h : 2*s ≤ n)

theorem sort_shape : (shape n s hs h).parts.sort (· ≥ ·) = [n-s, s] := by
  change ({n-s,s} : Multiset ℕ).sort (· ≥ ·) = _
  rw [Multiset.insert_eq_cons, Multiset.sort_cons _ _ _ (by simp; omega), Multiset.sort_singleton]

theorem durfee_shape (hs' : 2 ≤ s) :
    (YoungDiagram.ofPartition (shape n s hs h)).durfeeSize = 2 := by
  let D := YoungDiagram.ofPartition (shape n s hs h)
  have hl : 1 < D.durfeeSize := by
    rw [← D.mk_mem_iff_lt_durfeeSize, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_ofPartition, sort_shape]
    exact hs'
  have hu : ¬2 < D.durfeeSize := by
    rw [← D.mk_mem_iff_lt_durfeeSize, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.rowLen_ofPartition, sort_shape]
    exact Nat.not_lt_zero _
  change D.durfeeSize = 2
  omega

/-- A complete symmetric function embedded in the full graded ring. -/
def complete (m : ℕ) : SymmetricFunction ℂ := DirectSum.of _ m (stableHsymm ℂ m)

theorem schur_shape :
    DirectSum.of _ n (stableSchur ℂ (shape n s hs h)) =
      complete (n-s) * complete s - complete (n-(s-1)) * complete (s-1) := by
  have hr : (shape n s hs h).parts.card ≤ 2 := by simp [shape]
  have h0 : (YoungDiagram.ofPartition (shape n s hs h)).rowLen 0 = n-s := by
    rw [YoungDiagram.rowLen_ofPartition, sort_shape]; rfl
  have h1 : (YoungDiagram.ofPartition (shape n s hs h)).rowLen 1 = s := by
    rw [YoungDiagram.rowLen_ofPartition, sort_shape]; rfl
  rw [of_stableSchur_eq_det_hsymmInt _ hr, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, h0, h1, Nat.cast_zero, Nat.cast_one,
    sub_zero, add_zero, sub_add_cancel]
  rw [show ((n-s : ℕ) : ℤ) + 1 = ((n-(s-1) : ℕ) : ℤ) by omega,
    show (s : ℤ) - 1 = ((s-1 : ℕ) : ℤ) by omega]
  simp only [SymmetricFunction.hsymmInt_natCast, complete]

end HookLean.TwoRow
