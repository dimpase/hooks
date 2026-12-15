import HookMathlib.RestrictionPieri
import HookMathlib.Restriction

/-!
# Factorization of a separated skew Schur function

Both the skew function and the signed Young product pair against any
signed Young character by counting the same matrices. The signed
expansion of a Specht character therefore proves equality of all Schur
coordinates. The second diagram in the hook restriction is transposed;
this reverses its signs.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti ClassFunction YoungDiagram

variable {r m n j : ℕ} {μ ν : n.Partition} {α : m.Partition}

private def testSkew (j : ℕ) (μ : n.Partition) (α : m.Partition) :
    ClassFunction ℂ (Perm (Fin j)) →+ ℂ :=
  (schurCoeff μ).comp ((AddMonoidHom.mulLeft (schurTerm α)).comp (ch j))

private theorem testSkew_young {J : Type} [Fintype J] [DecidableEq J]
    (h : Within r (ofPartition μ) (ofPartition α)) (hn : n = m+j)
    (t : J → Bool) (v : J → ℕ) (hv : ∑ i, v i = j) :
    testSkew j μ α (youngClass j t v) =
      characterPairing (youngClass j (@Prod.fst Bool (Fin r))
        (removed (ofPartition μ) (ofPartition α))) (youngClass j t v) := by
  have hs : ∑ p : Side r, removed (ofPartition μ) (ofPartition α) p = j :=
    h.sum.trans (by omega)
  change schurCoeff μ (schurTerm α * ch j (youngClass j t v)) = _
  rw [young_pairing_table _ _ _ _ hs, ch_young _ _ hv]
  exact pieri_table h t v _

private theorem testSkew_specht (h : Within r (ofPartition μ) (ofPartition α)) (hn : n = m+j)
    (β : j.Partition) :
    testSkew j μ α (spechtClass β) =
      characterPairing (youngClass j (@Prod.fst Bool (Fin r))
        (removed (ofPartition μ) (ofPartition α))) (spechtClass β) := by
  rw [spechtClass, spechtClass_eq_matrix]
  simp only [map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [testSkew_young h hn _ _ (sum_matrix_margin β P (Hooks.mem_allowedPlans.mp hP))]

theorem lr_eq_young (h : Within r (ofPartition μ) (ofPartition α)) (hn : n = m+j)
    (β : j.Partition) :
    (lr μ α β : ℂ) = characterPairing (youngClass j (@Prod.fst Bool (Fin r))
      (removed (ofPartition μ) (ofPartition α))) (spechtClass β) := by
  rw [← testSkew_specht h hn]
  subst n
  change _ = schurCoeff μ (schurTerm α * ch j (spechtClass β))
  rw [spechtClass, ch_specht, schurTerm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule,
    schurCoeff, AddMonoidHom.coe_mk, ZeroHom.coe_mk, DirectSum.of_eq_same, lr_eq_schur]

/-- The skew shape is a union of disjoint horizontal and vertical segments.
Its Schur function is the characteristic of the corresponding signed Young character. -/
theorem skewSchur_eq_young (h : Within r (ofPartition μ) (ofPartition α)) (hn : n = m+j) :
    skewSchur j μ α = stableFrobeniusCharacteristic j
      (youngClass j (@Prod.fst Bool (Fin r)) (removed (ofPartition μ) (ofPartition α))) := by
  apply (stableSchurBasis ℂ j).repr.injective
  ext β
  rw [skewSchur_repr, stableSchurBasis_repr_stableFrobeniusCharacteristic,
    lr_eq_young h hn, characterPairing_symm]

/-- The characteristic is an isometry for the normalized character pairing. -/
theorem hallInner_frobenius (f g : ClassFunction ℂ (Perm (Fin j))) :
    stableHallInner ℂ j (stableFrobeniusCharacteristic j f) (stableFrobeniusCharacteristic j g) =
      characterPairing f g := by
  rw [stableHallInner_apply]
  conv_rhs => rw [← (spechtCharacterBasis j).sum_repr f]
  simp only [stableSchurBasis_repr_stableFrobeniusCharacteristic, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    spechtCharacterBasis_repr, spechtCharacterBasis_apply]

private def flipSide (r : ℕ) : Side r ≃ Side r where
  toFun p := (!p.1,p.2)
  invFun p := (!p.1,p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem young_transpose (h : Within r (ofPartition ν) (ofPartition α)) (hn : n = m+j) :
    youngClass j (@Prod.fst Bool (Fin r))
        (removed (ofPartition ν.conjugate) (ofPartition α.conjugate)) =
      youngClass j (fun p : Side r => !p.1) (removed (ofPartition ν) (ofPartition α)) := by
  have h' : Within r (ofPartition ν.conjugate) (ofPartition α.conjugate) := by
    rw [ofPartition_conjugate, ofPartition_conjugate]
    exact h.transpose
  apply ch_injective
  rw [ch_young _ _ (h'.sum.trans (by omega)), ch_young _ _ (h.sum.trans (by omega))]
  refine Fintype.prod_equiv (flipSide r) _ _ fun p => ?_
  have he : removed (ofPartition ν.conjugate) (ofPartition α.conjugate) p =
      removed (ofPartition ν) (ofPartition α) (flipSide r p) := by
    rw [ofPartition_conjugate, ofPartition_conjugate]
    rcases p with ⟨b,i⟩
    cases b <;> simp [flipSide, line, removed]
  rw [he]
  simp [flipSide]

/-- The pairing of separated skew functions counts matrices with the
capacity one on the same-kind cells. -/
theorem skew_pair_table (hμ : Within r (ofPartition μ) (ofPartition α))
    (hν : Within r (ofPartition ν) (ofPartition α)) (hn : n = m+j) :
    stableHallInner ℂ j (skewSchur j μ α) (skewSchur j ν.conjugate α.conjugate) =
      Nat.card (Table (@Prod.fst Bool (Fin r)) (fun p : Side r => !p.1)
        (removed (ofPartition μ) (ofPartition α))
        (removed (ofPartition ν) (ofPartition α)) Finset.univ) := by
  have hν' : Within r (ofPartition ν.conjugate) (ofPartition α.conjugate) := by
    rw [ofPartition_conjugate, ofPartition_conjugate]
    exact hν.transpose
  rw [skewSchur_eq_young hμ hn, skewSchur_eq_young hν' hn, hallInner_frobenius,
    young_transpose hν hn, young_pairing_table _ _ _ _ (hμ.sum.trans (by omega))]

end HookLean.Young
