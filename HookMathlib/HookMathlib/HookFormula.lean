import HookMathlib.Correctness
import HookMathlib.HookSlices
import HookMathlib.MatrixCharacter

/-!
# The hook polynomial and its signed binomial coefficients

The two layers of a matrix correspond to the two blocks of a signed
Young character. By Pieri, this character is the sum of two consecutive
hooks (one at the endpoints). Pairing it with two Specht characters
proves the exterior-power identity including its top coefficient.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti TauCeti.SymmetricFunction

variable {n : ℕ}

/-- The hooks in degree `n`, extended by zero for the upper endpoint. -/
def hookClass (n k : ℕ) : ClassFunction ℂ (Perm (Fin n)) :=
  if h : k < n then ClassFunction.ofCharacter (spechtModuleℂ (hookPartition n k h)).ρ else 0

theorem ch_hookClass (n k : ℕ) : ch n (hookClass n k) = hookSymm ℂ n k := by
  unfold hookClass hookSymm
  split
  · exact ch_specht _
  · exact map_zero _

theorem ch_slice {k : ℕ} (hk : k ≤ n) :
    ch n (youngClass n id (Hooks.sliceSizes n k)) =
      completeSymm ℂ (n-k) * elementarySymm ℂ k := by
  have hs : ∑ b, Hooks.sliceSizes n k b = n := by
    simp only [Fintype.sum_bool, Hooks.sliceSizes, ↓reduceIte, Bool.false_eq_true]
    omega
  rw [ch_young _ _ hs, Fintype.prod_bool, mul_comm]
  rfl

theorem slice_zero (hn : 0 < n) :
    youngClass n id (Hooks.sliceSizes n 0) = hookClass n 0 := by
  apply ch_injective n
  rw [ch_slice (Nat.zero_le _), ch_hookClass, hookSymm_zero ℂ hn, Nat.sub_zero, elementarySymm,
    stableEsymm_zero, of_stableSymmetricOne, mul_one]

theorem slice_step {k : ℕ} (hk : k < n) :
    youngClass n id (Hooks.sliceSizes n (k+1)) = hookClass n (k+1) + hookClass n k := by
  apply ch_injective n
  rw [ch_slice hk, map_add, ch_hookClass, ch_hookClass, hookSymm_step ℂ hk]

/-- Integer hook character, extended by zero. -/
def hookTrace (n k : ℕ) (g : Perm (Fin n)) : ℤ :=
  if h : k < n then spechtChar (hookPartition n k h) g else 0

theorem atPerm_hookClass (k : ℕ) (g : Perm (Fin n)) :
    atPerm g (hookClass n k) = (hookTrace n k g : ℂ) := by
  unfold hookClass hookTrace
  split <;> simp

theorem youngChar_slice_zero (hn : 0 < n) (g : Perm (Fin n)) :
    youngChar id (Hooks.sliceSizes n 0) g = hookTrace n 0 g := by
  apply Int.cast_injective (α := ℂ)
  rw [← atPerm_young, slice_zero hn, atPerm_hookClass]

theorem youngChar_slice_step {k : ℕ} (hk : k < n) (g : Perm (Fin n)) :
    youngChar id (Hooks.sliceSizes n (k+1)) g = hookTrace n (k+1) g + hookTrace n k g := by
  apply Int.cast_injective (α := ℂ)
  rw [← atPerm_young, slice_step hk, map_add, atPerm_hookClass, atPerm_hookClass, Int.cast_add]

/-- Coefficient of the hook polynomial, with zero outside the list of hooks. -/
def hookValue (μ ν : Nat.Partition n) (k : ℕ) : ℤ :=
  if h : k < n then (kronecker μ ν (hookPartition n k h) : ℤ) else 0

theorem sum_hookTrace (μ ν : Nat.Partition n) (k : ℕ) :
    ∑ g, spechtChar μ g * spechtChar ν g * hookTrace n k g =
      (n.factorial : ℤ) * hookValue μ ν k := by
  by_cases h : k < n
  · simpa only [hookTrace, hookValue, h, ↓reduceDIte] using
      specht_product_sum μ ν (hookPartition n k h)
  · simp [hookTrace, hookValue, h]

theorem sum_youngSlice (μ ν : Nat.Partition n) (k : ℕ) :
    ∑ g, spechtChar μ g * spechtChar ν g * youngChar id (Hooks.sliceSizes n k) g =
      (n.factorial : ℤ) * Hooks.matrixCoeff n (coordinates μ) (coordinates ν) k := by
  simp only [specht_eq_matrix]
  exact Hooks.sum_expandedChar n _ _ k fun P hP => sum_matrix_margin μ P (Hooks.mem_allowedPlans.mp hP)

/-- The exterior-power identity in `ℤ[X]` for the actual Specht multiplicities. -/
theorem exterior_identity (μ ν : Nat.Partition n) (hn : 0 < n) :
    Hooks.exteriorIdentity n (hookValue μ ν) (Hooks.witnesses n (coordinates μ) (coordinates ν))
      Hooks.table (Hooks.epsilon (coordinates μ) (coordinates ν)) := by
  rw [Hooks.exteriorIdentity, ← Hooks.witnesses_polynomial]
  have hfac : (n.factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply Hooks.series_shift
  · apply mul_left_cancel₀ hfac
    rw [← sum_youngSlice]
    simp only [youngChar_slice_zero hn, sum_hookTrace]
  · intro k hk
    apply mul_left_cancel₀ hfac
    rw [← sum_youngSlice]
    simp only [youngChar_slice_step hk, mul_add, Finset.sum_add_distrib, sum_hookTrace]
  · simp [hookValue]

/-- The hook polynomial as a sum of signed shifted powers of `1 + X`. -/
theorem hook_polynomial (μ ν : Nat.Partition n) (hn : 0 < n) :
    Hooks.series n (hookValue μ ν) =
      ∑ x ∈ Hooks.witnesses n (coordinates μ) (coordinates ν),
        Polynomial.C (Hooks.epsilon (coordinates μ) (coordinates ν) x) *
          Hooks.contribution (Hooks.table x) :=
  Hooks.series_eq hn (fun _ hx => (Hooks.mem_witnesses.mp hx).1) (exterior_identity μ ν hn)

/-- **Theorem 1.2**, the signed binomial formula for every hook. -/
theorem hook_formula (μ ν : Nat.Partition n) {a : ℕ} (ha : a < n) :
    (kronecker μ ν (hookPartition n a ha) : ℤ) =
      ∑ x ∈ Hooks.witnesses n (coordinates μ) (coordinates ν),
        Hooks.epsilon (coordinates μ) (coordinates ν) x *
          (Hooks.binomial (Hooks.table x) a : ℤ) := by
  simpa only [hookValue, ha, ↓reduceDIte] using
    Hooks.hook_formula (exterior_identity μ ν (by omega)) ha

/-- The two quantitative assertions of Theorem 1.2 for the same index set. -/
theorem hook_formula_bounds (μ ν : Nat.Partition n) (hn : 0 < n) :
    (Hooks.witnesses n (coordinates μ) (coordinates ν)).card ≤
      (rank μ).factorial * (rank ν).factorial * (n+1)^(4*rank μ*rank ν-rank μ-rank ν+1) ∧
    ∀ x : Hooks.Witness (rank μ) (rank ν) n, ∀ a : ℕ,
      (Hooks.epsilon (coordinates μ) (coordinates ν) x *
        (Hooks.binomial (Hooks.table x) a : ℤ)).natAbs ≤ 2^(4*rank μ*rank ν-1) :=
  ⟨Hooks.witnesses_card (rank_pos μ hn) (rank_pos ν hn) n _ _, Hooks.term_abs _ _⟩

end HookLean.Young
