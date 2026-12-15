import HookMathlib.YoungCharacter
import TauCeti.RepresentationTheory.Symmetric.Stable.FrobeniusCharacteristic

/-!
# Signed Young characters under the Frobenius characteristic

The fixed-coloring formula is a class function. Its Frobenius characteristic
is the product of the complete symmetric functions in the trivial blocks
and the elementary symmetric functions in the sign blocks. We prove the
identity after specializing to each finite alphabet. The single-block
cases are Tau Ceti's characteristic formulas for the two linear characters.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti TauCeti.SymmetricFunction MvPolynomial

variable {n : ℕ}

/-- Embed the degree-`n` characteristic in the full ring, so products for
different block sizes can be taken without any casts of degrees. -/
def ch (n : ℕ) : ClassFunction ℂ (Perm (Fin n)) →+ SymmetricFunction ℂ :=
  (DirectSum.of (fun j => ↥(stableSymmetricSubmodule ℂ j)) n).comp
    (stableFrobeniusCharacteristic n).toLinearMap.toAddMonoidHom

theorem ch_apply (f : ClassFunction ℂ (Perm (Fin n))) :
    ch n f = DirectSum.of _ n (stableFrobeniusCharacteristic n f) := rfl

theorem ch_injective (n : ℕ) : Function.Injective (ch n) :=
  (DirectSum.of_injective (β := fun j => ↥(stableSymmetricSubmodule ℂ j)) n).comp
    (stableFrobeniusCharacteristic n).injective

theorem ch_specht (μ : Nat.Partition n) :
    ch n (ClassFunction.ofCharacter (spechtModuleℂ μ).ρ) =
      DirectSum.of _ n (stableSchur ℂ μ) := by
  rw [ch_apply, stableFrobeniusCharacteristic_spechtCharacter]

/-- An integer-valued class function in the ungrouped power-sum formula.
Clear the factorial on both sides before multiplying the block sums. -/
theorem cycle_sum_ch (d : ℕ) (f : ClassFunction ℂ (Perm (Fin n))) (z : Perm (Fin n) → ℤ)
    (hz : ∀ g, f.val g = (z g : ℂ)) :
    ∑ g, (z g : MvPolynomial (Fin d) ℂ) * cycleProduct (psum (Fin d) ℂ) g =
      (n.factorial : MvPolynomial (Fin d) ℂ) * specialization ℂ d (ch n f) := by
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [ch_apply, specialization_of,
    coe_stableSymmetricProj_stableFrobeniusCharacteristic_eq_sum_psumPart]
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ hn]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hz, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
  rfl

private def single (d : ℕ) (b : Bool) (m : ℕ) : MvPolynomial (Fin d) ℂ :=
  if b then esymm (Fin d) ℂ m else hsymm (Fin d) ℂ m

private theorem blockSum_psum (d : ℕ) (b : Bool) (m : ℕ) :
    blockSum (psum (Fin d) ℂ) b m = (m.factorial : MvPolynomial (Fin d) ℂ) * single d b m := by
  cases b
  · have h := cycle_sum_ch d
      (ClassFunction.ofCharacter (Representation.trivial ℂ (Perm (Fin m)) ℂ))
      (fun _ => 1) (fun g => by simp [Representation.char_trivial])
    simpa only [blockSum, single, Bool.false_eq_true, ↓reduceIte, Int.cast_one, ch_apply,
      stableFrobeniusCharacteristic_trivial, specialization_of, coe_stableSymmetricProj_stableHsymm]
      using h
  · have h := cycle_sum_ch d
      (ClassFunction.ofCharacter (Representation.ofLinearCharacter (signLinearCharacter ℂ (Fin m))))
      (fun g => (Perm.sign g : ℤ)) (fun g => by simp [Representation.char_ofLinearCharacter])
    simpa only [blockSum, single, ↓reduceIte, ch_apply, stableFrobeniusCharacteristic_sign,
      specialization_of, coe_stableSymmetricProj_stableEsymm] using h

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The signed Young character, as a complex class function. -/
def youngClass (n : ℕ) (s : I → Bool) (r : I → ℕ) : ClassFunction ℂ (Perm (Fin n)) :=
  ⟨fun g => (youngChar s r g : ℂ),
    ClassFunction.mem_iff.mpr fun g x => congrArg Int.cast (youngChar_conj s r g x)⟩

theorem youngClass_apply (s : I → Bool) (r : I → ℕ) (g : Perm (Fin n)) :
    (youngClass n s r).val g = (youngChar s r g : ℂ) := rfl

/-- The Frobenius image of the signed Young character with arbitrary
ordered blocks. In particular, a block of size zero contributes one. -/
theorem ch_young (s : I → Bool) (r : I → ℕ) (hr : ∑ i, r i = n) :
    ch n (youngClass n s r) = ∏ i, if s i then
      DirectSum.of _ (r i) (stableEsymm ℂ (r i)) else
      DirectSum.of _ (r i) (stableHsymm ℂ (r i)) := by
  refine ext_specialization fun d => ?_
  apply mul_left_cancel₀ (show (n.factorial : MvPolynomial (Fin d) ℂ) ≠ 0 from
    Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← cycle_sum_ch d _ (youngChar s r) (youngClass_apply s r),
    youngChar_cycle_sum _ (single d) (blockSum_psum d) s r hr, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  cases h : s i <;> simp [single]

end HookLean.Young
