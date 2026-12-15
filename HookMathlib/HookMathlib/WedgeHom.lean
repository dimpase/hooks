import HookMathlib.WedgeStandard
import HookMathlib.RepresentationSums
import HookMathlib.Restriction

/-!
# The graded Hom spaces of Sections 6 and 7

The series on the left of the exterior-power identity is formed using
the actual exterior powers. Its coefficients are both the matrix
coefficients before cancellation and the two adjacent hook values.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti ClassFunction Polynomial Representation

variable {n j : ℕ}

theorem permWedge_class (n j : ℕ) :
    ofCharacter ((permRep n).exteriorPower j) = youngClass n id (Hooks.sliceSizes n j) := by
  ext g
  rw [ofCharacter_apply, permWedge_character, youngClass_apply]

/-- A single signed Young summand of the target. -/
theorem permWedge_table {I : Type} [Fintype I] [DecidableEq I] {r : I → ℕ}
    (s : I → Bool) (f : Coloring n r) (j : ℕ) :
    Module.finrank ℂ (IntertwiningMap ((permRep n).exteriorPower j) (signedYoung ℂ s f).ρ) =
      Nat.card (Table s id r (Hooks.sliceSizes n j) Finset.univ) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin n))).ne')
  apply Nat.cast_injective (R := ℂ)
  rw [← characterPairing_ofCharacter_eq_finrank, signedYoung_class, permWedge_class,
    young_pairing_table s id r _ (coloring_total f)]

variable (μ ν : Nat.Partition n)

/-- The exterior-power multiplicity before removing the invariant line. -/
def wedgeMultiplicity (j : ℕ) : ℕ :=
  Symmetric.multiplicity (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ ((permRep n).exteriorPower j)

theorem stdWedge_kronecker (hj : j < n) :
    Symmetric.multiplicity (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ ((stdRep n).exteriorPower j) =
      kronecker μ ν (hookPartition n j hj) := by
  let := invertibleOfNonzero (Nat.cast_ne_zero (R := ℂ) |>.mpr
    (Nat.card_pos (α := Perm (Fin n))).ne')
  obtain ⟨e⟩ := stdWedge_specht hj
  apply Nat.cast_injective (R := ℂ)
  rw [kronecker, Symmetric.multiplicity, Symmetric.multiplicity,
    ← card_inv_mul_sum_char_mul_char_eq_finrank, ← card_inv_mul_sum_char_mul_char_eq_finrank,
    char_iso e]

theorem permWedge_matrix (j : ℕ) :
    (wedgeMultiplicity μ ν j : ℤ) = Hooks.matrixCoeff n (coordinates μ) (coordinates ν) j := by
  have hn : (Nat.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  apply Int.cast_injective (α := ℂ)
  apply mul_left_cancel₀ hn
  rw [Int.cast_natCast, wedgeMultiplicity, Symmetric.multiplicity,
    ← card_inv_mul_sum_char_mul_char_eq_finrank, mul_inv_cancel_left₀ hn,
    char_tensor, Nat.card_perm, Nat.card_fin, ← Int.cast_natCast, ← Int.cast_mul,
    ← sum_youngSlice, Int.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he := eq_of_isConj (youngClass n id (Hooks.sliceSizes n j))
    (show IsConj a⁻¹ a from Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv a))
  rw [youngClass_apply, youngClass_apply] at he
  simp only [permWedge_character, he, Pi.mul_apply, FDRep.character_ρ,
    character_spechtModuleℂ_intCast, Int.cast_mul]

theorem permWedge_hom (hn : 0 < n) (hj : j ≤ n) :
    (wedgeMultiplicity μ ν j : ℤ) = hookPair μ ν j := by
  rw [permWedge_matrix]
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← sum_youngSlice]
  cases j with
  | zero => simp only [youngChar_slice_zero hn, sum_hookTrace, hookPair_zero]
  | succ i =>
    simp only [youngChar_slice_step hj, mul_add, Finset.sum_add_distrib, sum_hookTrace, hookPair_succ]

/-- Equation (wedge), including the constant and top coefficients. -/
theorem permWedge_series (hn : 0 < n) :
    Hooks.series (n+1) (fun j => (wedgeMultiplicity μ ν j : ℤ)) =
      (1 + X) * Hooks.series n (hookValue μ ν) := by
  symm
  apply Hooks.series_shift
  · exact (permWedge_hom μ ν hn (Nat.zero_le _)).trans (hookPair_zero μ ν)
  · exact fun j hj => (permWedge_hom μ ν hn hj).trans (hookPair_succ μ ν j)
  · simp [hookValue]

end HookLean.Young
