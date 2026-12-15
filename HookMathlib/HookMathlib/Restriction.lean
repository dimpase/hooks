import HookMathlib.RestrictionBlocks
import HookMathlib.HookFormula
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner

/-!
# Two consecutive hooks

Lemma 7.1 follows by restricting to the subgroup on two complementary
blocks. The sign on the second block transposes the second Specht index.
We give both the integer tableau count and the Hall inner product of skew
Schur functions, defined by their Schur expansion.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti TauCeti.SymmetricFunction ClassFunction YoungDiagram

variable {m j n : ℕ}

/-- Two consecutive hook multiplicities. The missing predecessor at `j = 0` is zero. -/
def hookPair (μ ν : Nat.Partition n) (j : ℕ) : ℤ :=
  hookValue μ ν j + if j = 0 then 0 else hookValue μ ν (j-1)

theorem hookPair_zero (μ ν : Nat.Partition n) : hookPair μ ν 0 = hookValue μ ν 0 := by
  simp [hookPair]

theorem hookPair_succ (μ ν : Nat.Partition n) (j : ℕ) :
    hookPair μ ν (j+1) = hookValue μ ν (j+1) + hookValue μ ν j := by
  simp [hookPair]

def trivialClass (n : ℕ) :=
  ofCharacter (Representation.trivial ℂ (Perm (Fin n)) ℂ)

def signClass (n : ℕ) :=
  ofCharacter (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin n)))

/-- The exterior-power slice is induced from the trivial and sign characters. -/
theorem slice_eq_inductionProduct (m j : ℕ) :
    youngClass (m+j) id (Hooks.sliceSizes (m+j) j) =
      inductionProduct (trivialClass m) (signClass j) := by
  apply ch_injective
  rw [ch_slice (Nat.le_add_left j m), Nat.add_sub_cancel, ch_apply,
    stableFrobenius_inductionProduct, trivialClass, signClass,
    stableFrobeniusCharacteristic_trivial, stableFrobeniusCharacteristic_sign,
    completeSymm, elementarySymm, DirectSum.of_mul_of, gMul_mul_stableSymmetricSubmodule]

private def pointwise {G : Type} [Group G] (f : ClassFunction ℂ G) :
    ClassFunction ℂ G →ₗ[ℂ] ClassFunction ℂ G where
  toFun h := ⟨fun x => f.val x * h.val x, mem_iff.mpr fun x g => by simp⟩
  map_add' _ _ := Subtype.ext (funext fun x => mul_add _ _ _)
  map_smul' c h := Subtype.ext (funext fun x => mul_left_comm _ c _)

private theorem pointwise_apply {G : Type} [Group G] (f h : ClassFunction ℂ G) (x : G) :
    (pointwise f h).val x = f.val x * h.val x := rfl

private theorem sign_second (α : Nat.Partition m) (β : Nat.Partition j) :
    pointwise (externalProduct (trivialClass m) (signClass j))
        (externalProduct (spechtClass α) (spechtClass β)) =
      externalProduct (spechtClass α) (spechtClass β.conjugate) := by
  ext p
  simp only [pointwise_apply, externalProduct_apply, trivialClass, signClass, ofCharacter_apply,
    Representation.char_trivial, Module.finrank_self, Nat.cast_one,
    Representation.char_ofLinearCharacter, coe_signLinearCharacter_apply, FDRep.character_ρ,
    character_spechtModuleℂ_intCast,
    spechtChar_conjugate, Int.cast_mul, one_mul]
  ring

private theorem hookPair_eq_pairing (μ ν : Nat.Partition n) (hj : j < n) :
    (hookPair μ ν j : ℂ) = characterPairing (youngClass n id (Hooks.sliceSizes n j))
      (pointwise (spechtClass μ) (spechtClass ν)) := by
  have h : (∑ g, spechtChar μ g * spechtChar ν g * youngChar id (Hooks.sliceSizes n j) g) =
      (n.factorial : ℤ) * hookPair μ ν j := by
    cases j with
    | zero => simp only [youngChar_slice_zero hj, sum_hookTrace, hookPair_zero]
    | succ j =>
      simp only [youngChar_slice_step (show j < n by omega), hookPair_succ,
        mul_add, Finset.sum_add_distrib, sum_hookTrace]
  rw [characterPairing_apply, Nat.card_perm, Nat.card_fin]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, ← Int.cast_natCast, ← Int.cast_mul, ← h, Int.cast_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [pointwise_apply, youngClass_apply, spechtClass_apply, spechtChar_inv, Int.cast_mul]
  ring

private theorem pairing_sign_second (μ ν : Nat.Partition (m+j)) :
    characterPairing (inductionProduct (trivialClass m) (signClass j))
        (pointwise (spechtClass μ) (spechtClass ν)) =
      characterPairing (pointwise (externalProduct (trivialClass m) (signClass j))
        (comap (Perm.finSumPermHom m j) (spechtClass μ)))
        (comap (Perm.finSumPermHom m j) (spechtClass ν)) := by
  rw [pairing_inductionProduct, characterPairing_apply, characterPairing_apply]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [pointwise_apply, comap_apply, map_inv, spechtClass_apply, spechtChar_inv, mul_assoc]

/-- **Lemma 7.1**, with the two complementary block sizes given explicitly. -/
theorem hookPair_lr_add (μ ν : Nat.Partition (m+j)) (hj : j < m+j) :
    hookPair μ ν j = ∑ α : Nat.Partition m, ∑ β : Nat.Partition j,
      (lr μ α β : ℤ) * lr ν α β.conjugate := by
  apply Int.cast_injective (α := ℂ)
  rw [hookPair_eq_pairing μ ν hj, slice_eq_inductionProduct, pairing_sign_second,
    specht_restriction μ]
  simp only [map_sum, map_smul, sign_second, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, ← lr_eq_pairing, Int.cast_sum, Int.cast_mul, Int.cast_natCast]

/-- **Lemma 7.1**, the nonnegative sum of products of Littlewood–Richardson coefficients. -/
theorem hookPair_lr (μ ν : Nat.Partition n) (hj : j < n) :
    hookPair μ ν j = ∑ α : Nat.Partition (n-j), ∑ β : Nat.Partition j,
      (lr μ α β : ℤ) * lr ν α β.conjugate := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj.le
  rw [Nat.add_sub_cancel]
  exact hookPair_lr_add μ ν hj

/-- The skew Schur function in degree `j`, defined by its Schur coefficients. -/
def skewSchur (j : ℕ) (μ : Nat.Partition n) (α : Nat.Partition m) :
    stableSymmetricSubmodule ℂ j :=
  ∑ β : Nat.Partition j, (lr μ α β : ℂ) • stableSchur ℂ β

theorem skewSchur_repr (μ : Nat.Partition n) (α : Nat.Partition m) (β : Nat.Partition j) :
    (stableSchurBasis ℂ j).repr (skewSchur j μ α) β = (lr μ α β : ℂ) := by
  classical
  simp [skewSchur, Finsupp.finsetSum_apply, Finsupp.single_apply]

open scoped Classical in
/-- **Lemma 7.1**, the skew Schur formula. Only subdiagrams common to both
shapes contribute. The second skew shape is transposed. -/
theorem hookPair_skew (μ ν : Nat.Partition n) (hj : j < n) :
    (hookPair μ ν j : ℂ) =
      ∑ α : Nat.Partition (n-j) with ofPartition α ≤ ofPartition μ ∧ ofPartition α ≤ ofPartition ν,
        stableHallInner ℂ j (skewSchur j μ α) (skewSchur j ν.conjugate α.conjugate) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj.le
  rw [Nat.add_sub_cancel, hookPair_lr_add μ ν hj, Int.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun α _ => ?_
  split
  · rw [stableHallInner_apply, Int.cast_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hc := lr_conjugate ν α β.conjugate
    rw [Nat.Partition.conjugate_conjugate] at hc
    rw [skewSchur_repr, skewSchur_repr, hc, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  · rename_i h
    rcases not_and_or.mp h with h | h <;> simp [lr_zero_of_not_le h]

end HookLean.Young
