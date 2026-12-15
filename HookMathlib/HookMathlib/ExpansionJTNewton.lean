import HookMathlib.ExpansionJTLaplace
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.JacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum

/-!
# The executable Jacobi–Trudi sample as a specialized Schur function

Apply the involution exchanging elementary and complete symmetric functions
to Newton's identities. After the power-sum specialization `p_m = m x_m`,
the resulting recurrence is the one implemented by `JT.entries`. The
factorial-scaled determinant is therefore the integer `jtSample`.
-/

noncomputable section
namespace HookLean.JT

open TauCeti YoungDiagram
open TauCeti.SymmetricFunction

variable (R : Type*) [CommRing R]

/-- Newton's identity for the complete symmetric functions. -/
theorem newton_complete (r : ℕ) :
    ((r+1 : ℕ) : SymmetricFunction R) * DirectSum.of _ (r+1) (stableHsymm R (r+1)) =
      ∑ j ∈ Finset.range (r+1), DirectSum.of _ j (stableHsymm R j) *
        DirectSum.of _ (r-j+1) (stablePsum R (Nat.succ_ne_zero (r-j))) := by
  have hh := congrArg (SymmetricFunction.omega R) (mul_of_stableEsymm_eq_sum R r)
  simp only [map_mul, map_add, map_natCast, map_one, map_sum, map_neg, map_pow,
    omega_of_stableEsymm, omega_of_stablePsum] at hh
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hh
  rw [Nat.cast_succ]
  refine hh.trans (Finset.sum_congr rfl fun j _ => ?_)
  simp only [pow_succ, mul_neg_one, neg_neg]
  rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

variable [Algebra ℚ R]

/-- The list starts at `x₁`, and omitted coordinates are zero. -/
def weightedEval (x : Point) : SymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.aeval (fun j : ℕ => ((j+1 : ℕ) : R) * (x.getD j 0 : R))).comp
    (psumAlgEquiv R).symm.toAlgHom

theorem weightedEval_psum (x : Point) {m : ℕ} (hm : m ≠ 0) :
    weightedEval R x (DirectSum.of _ m (stablePsum R hm)) =
      (m : R) * (x.getD (m-1) 0 : R) := by
  simp only [weightedEval, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    psumAlgEquiv_symm_of_stablePsum, MvPolynomial.aeval_X]
  rw [Nat.sub_add_cancel (by omega)]

theorem H_eq_eval (x : Point) (j : ℕ) :
    (H x j : R) = (fact j : R) * weightedEval R x (SymmetricFunction.hsymmInt R j) := by
  rw [SymmetricFunction.hsymmInt_natCast]
  refine H_eq_of_recurrence x (fun i => weightedEval R x (DirectSum.of _ i (stableHsymm R i)))
    ?_ ?_ j
  · simp [stableHsymm_zero]
  · intro r
    have hh := congrArg (weightedEval R x) (newton_complete R r)
    simp only [map_mul, map_natCast, map_sum, weightedEval_psum, Nat.add_sub_cancel] at hh
    refine hh.trans (Finset.sum_congr rfl fun k hk => ?_)
    have := Finset.mem_range.mp hk
    rw [show r - k + 1 = r + 1 - k by omega]

variable {n : ℕ}

/-- The Jacobi–Trudi code evaluates `n!` times the Schur function after
the substitution `p_m = m x_m`. The equality holds for all sample points. -/
theorem sample_eq_schur (μ : Nat.Partition n) (x : Point) :
    (jtSample (ofPartition μ).rowLens x : R) =
      (fact n : R) * weightedEval R x (DirectSum.of _ n (stableSchur R μ)) := by
  let a : Fin μ.parts.card → ℕ := fun r => (ofPartition μ).rowLen r
  have ha : List.ofFn a = (ofPartition μ).rowLens := by
    apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp [a]
  have hc : List.ofFn (fun i : Fin μ.parts.card => i.val) = List.range μ.parts.card := by
    apply List.ext_getElem <;> simp
  have hdeg : (∑ r, shifted a 0 r) + (∑ j : Fin μ.parts.card, (j.val : ℤ)) = n := by
    simp only [shifted, Nat.zero_add, Finset.sum_sub_distrib, sub_add_cancel]
    rw [← Nat.cast_sum, ← List.sum_ofFn, ha, sum_rowLens_eq_card, card_ofPartition]
  have h := laplace_eq_det x (fun j => weightedEval R x (SymmetricFunction.hsymmInt R j))
    (fun j hj => by rw [SymmetricFunction.hsymmInt_of_neg hj, map_zero]) (H_eq_eval R x)
    a (fun i => i.val) 0 n le_rfl hdeg
  rw [ha, hc] at h
  rw [jtSample, sum_rowLens_eq_card, card_ofPartition, length_rowLens, colLen_zero_ofPartition,
    of_stableSchur_eq_det_hsymmInt μ le_rfl, AlgHom.map_det]
  rw [h]
  congr 2
  ext i j
  simp [shifted, a]

end HookLean.JT
