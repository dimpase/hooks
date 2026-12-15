import HookMathlib.TwoRowCounts
import HookMathlib.TwoRowShape
import HookMathlib.YoungFrobenius
import HookMathlib.Kronecker

/-!
# A rank-two family requiring logarithmically many output bits

Jacobi–Trudi identifies the character of the two-row partition with the
difference of the two subset characters. Apply the three differences
to the signed orbit calculation, with all marks trivial.
-/

noncomputable section
namespace HookLean.TwoRow

open Young Hooks Equiv TauCeti

variable {n s : ℕ}

private theorem ch_subsets (n a : ℕ) (ha : a ≤ n) :
    ch n (youngClass n (fun _ => false) (sliceSizes n a)) = complete (n-a) * complete a := by
  have h : ∑ i, sliceSizes n a i = n := by
    simp only [Fintype.sum_bool, sliceSizes, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [ch_young _ _ h]
  simp only [Fintype.prod_bool, sliceSizes, complete, Bool.false_eq_true, ↓reduceIte]
  exact mul_comm _ _

/-- The character of `(n-s,s)` counts fixed `s`-subsets minus fixed
`(s-1)`-subsets, including the empty subset when `s = 1`. -/
theorem specht_shape (hs : 0 < s) (h : 2*s ≤ n) (g : Perm (Fin n)) :
    spechtChar (shape n s hs h) g = subsets n s g - subsets n (s-1) g := by
  have he : ClassFunction.ofCharacter (spechtModuleℂ (shape n s hs h)).ρ =
      youngClass n (fun _ => false) (sliceSizes n s) -
        youngClass n (fun _ => false) (sliceSizes n (s-1)) := by
    apply ch_injective n
    rw [ch_specht, schur_shape, map_sub, ch_subsets _ _ (by omega), ch_subsets _ _ (by omega)]
  have hg := congrArg (fun f : ClassFunction ℂ (Perm (Fin n)) => f.val g) he
  change (ClassFunction.ofCharacter _).val g =
    (youngClass n (fun _ => false) (sliceSizes n s)).val g -
      (youngClass n (fun _ => false) (sliceSizes n (s-1))).val g at hg
  rw [ClassFunction.ofCharacter_apply, FDRep.character_ρ, character_spechtModuleℂ_intCast,
    youngClass_apply, youngClass_apply] at hg
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sub]
  exact hg

/-- The two-row output-size example of Section 1, for all `3s ≤ n`. -/
theorem kronecker_shape (n s : ℕ) (hs : 0 < s) (hn : 3*s ≤ n) :
    let ρ := shape n s hs (by omega)
    kronecker ρ ρ ρ = s/2 + 1 := by
  dsimp only
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [← specht_product_sum]
  simp_rw [specht_shape]
  exact sum_difference n s hs hn

open ClassBound

/-- With `s = ⌊n/3⌋`, the output differs from the bit length of `n`
by at most three bits. The input has Durfee rank exactly two. -/
theorem output_bits (n : ℕ) (hn : 6 ≤ n) :
    ∃ ρ : n.Partition, (YoungDiagram.ofPartition ρ).durfeeSize = 2 ∧
      kronecker ρ ρ ρ = n/6 + 1 ∧ bits n ≤ bits (kronecker ρ ρ ρ) + 3 ∧
      bits (kronecker ρ ρ ρ) ≤ bits n := by
  let ρ := shape n (n/3) (by omega) (by omega)
  have he : kronecker ρ ρ ρ = n/6+1 := by
    have h : kronecker ρ ρ ρ = n/3/2 + 1 := kronecker_shape _ _ (by omega) (by omega)
    rw [h, Nat.div_div_eq_div_mul]
  refine ⟨ρ, durfee_shape _ _ (by omega), he, ?_⟩
  rw [he]
  constructor
  · apply bits_le_of_lt
    rw [pow_add]
    have h := lt_two_pow_bits (n/6+1)
    omega
  · exact bits_le_of_lt (lt_of_le_of_lt (by omega) (lt_two_pow_bits n))

end HookLean.TwoRow
