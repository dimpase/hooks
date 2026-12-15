import HookMathlib.Multiplicity
import HookLean.JacobiTrudi

/-!
# A concrete standard representation

Represent functions on n + 1 points modulo constants by the unique function
vanishing at zero. The remaining n coordinates transform by permuting all
n + 1 values and subtracting the new value at zero. Its character counts
fixed points minus one. For S₃ we check the samples of shape (2,1) against
this representation and compute an actual intertwiner-space dimension.
-/

noncomputable section
namespace HookLean.Symmetric

open Equiv

variable {n : ℕ}

private def liftZero (x : Fin n → ℚ) : Fin (n+1) → ℚ := Fin.cases 0 x

@[simp] private theorem liftZero_zero (x : Fin n → ℚ) : liftZero x 0 = 0 := rfl

@[simp] private theorem liftZero_succ (x : Fin n → ℚ) (i : Fin n) :
    liftZero x i.succ = x i := by simp [liftZero]

private theorem liftZero_add (x y : Fin n → ℚ) (i : Fin (n+1)) :
    liftZero (x+y) i = liftZero x i + liftZero y i := by
  cases i using Fin.cases <;> simp

private theorem liftZero_smul (c : ℚ) (x : Fin n → ℚ) (i : Fin (n+1)) :
    liftZero (c • x) i = c * liftZero x i := by
  cases i using Fin.cases <;> simp

private def standardMap (g : Sn (n+1)) : Module.End ℚ (Fin n → ℚ) where
  toFun x i := liftZero x (g⁻¹ i.succ) - liftZero x (g⁻¹ 0)
  map_add' x y := by
    funext i
    simp only [liftZero_add, Pi.add_apply]
    abel
  map_smul' c x := by
    funext i
    simp [liftZero_smul, mul_sub]

private theorem liftZero_action (g : Sn (n+1)) (x : Fin n → ℚ) (i : Fin (n+1)) :
    liftZero (standardMap g x) i = liftZero x (g⁻¹ i) - liftZero x (g⁻¹ 0) := by
  cases i using Fin.cases
  · simp
  · rw [liftZero_succ]; rfl

/-- The standard representation of Sₙ₊₁ over the rational numbers. -/
def standard (n : ℕ) : Representation ℚ (Sn (n+1)) (Fin n → ℚ) where
  toFun := standardMap
  map_one' := by
    apply LinearMap.ext
    intro x
    funext i
    change liftZero x ((1 : Sn (n+1))⁻¹ i.succ) - liftZero x ((1 : Sn (n+1))⁻¹ 0) = x i
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    funext i
    change liftZero x ((g*h)⁻¹ i.succ) - liftZero x ((g*h)⁻¹ 0) =
      liftZero (standardMap h x) (g⁻¹ i.succ) - liftZero (standardMap h x) (g⁻¹ 0)
    simp only [liftZero_action, mul_inv_rev, Perm.mul_apply]
    abel

private theorem liftedBasis (i : Fin n) (j : Fin (n+1)) :
    liftZero (Pi.basisFun ℚ (Fin n) i) j = if j = i.succ then 1 else 0 := by
  cases j using Fin.cases <;> simp [Pi.basisFun_apply, Pi.single_apply, (Fin.succ_ne_zero i).symm]

private theorem correction (j : Fin (n+1)) :
    (∑ i : Fin n, if j = i.succ then (1 : ℚ) else 0) =
      1 - (if j = 0 then 1 else 0) := by
  have h : (∑ i : Fin (n+1), if j = i then (1 : ℚ) else 0) = 1 := by simp
  rw [Fin.sum_univ_succ] at h
  exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)

private theorem fixed (g : Sn n) :
    (g.partition.parts.count 1 : ℚ) = ∑ j : Fin n, if g j = j then (1 : ℚ) else 0 := by
  have h : 1 ∉ g.cycleType := fun h' => (lt_irrefl 1) (Perm.one_lt_of_mem_cycleType h')
  have hc : g.supportᶜ = Finset.univ.filter (fun i => g i = i) := by
    ext i; simp
  rw [Perm.parts_partition, Multiset.count_add, Multiset.count_eq_zero_of_notMem h,
      Multiset.count_replicate_self, zero_add, ← Finset.card_compl, hc, Finset.card_filter,
      Nat.cast_sum]
  simp

theorem standard_character (g : Sn (n+1)) :
    (standard n).character g = (g.partition.parts.count 1 : ℚ) - 1 := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin n))]
  change (∑ i : Fin n, LinearMap.toMatrix (Pi.basisFun ℚ (Fin n))
    (Pi.basisFun ℚ (Fin n)) (standardMap g) i i) = _
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  change (∑ i : Fin n, (liftZero (Pi.basisFun ℚ (Fin n) i) (g⁻¹ i.succ) -
    liftZero (Pi.basisFun ℚ (Fin n) i) (g⁻¹ 0))) = _
  have hf (i : Fin (n+1)) : g⁻¹ i = i ↔ g i = i := by
    rw [← g.injective.eq_iff, show g (g⁻¹ i) = i from g.apply_symm_apply i, eq_comm]
  simp only [liftedBasis, Finset.sum_sub_distrib, correction, hf]
  rw [fixed, Fin.sum_univ_succ (fun i => if g i = i then (1 : ℚ) else 0)]
  abel

/-- Concrete two-dimensional instance. -/
abbrev standardRep : Representation ℚ (Sn 3) (Fin 2 → ℚ) := standard 2

theorem standard_isRow : IsRow standardRep JT.standard3 := by
  intro g
  have h : ∀ a ∈ Grid.layer 3 3, JT.standard3 a = (a.getD 0 0 : ℤ) - 1 := by decide
  rw [h (idx g) (idx_mem g), Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact (standard_character g).symm

theorem standard_multiplicity : multiplicity standardRep standardRep standardRep = 1 := by
  have eq := interpolation_multiplicity standard_isRow standard_isRow standard_isRow
    JT.grid_standard3 JT.grid_standard3 JT.grid_standard3
  have val : fromSamples 3 (jtSample [2,1]) (jtSample [2,1]) (jtSample [2,1]) = 1 := by decide
  rw [val] at eq
  exact Int.ofNat_inj.mp eq.symm

end HookLean.Symmetric

