import HookMathlib.DoubleLossTables

/-!
# The skew side of the deficit comparison

We use natural numbers for the nonnegative terms. At a degree of interest,
every nonzero term either preserves the square with all four margins
bounded by `m+1`, or removes its southeast corner.
-/

noncomputable section
namespace HookLean.Young.Loss
open TauCeti YoungDiagram Finset

variable {n k m j : ℕ} {μ : n.Partition} {α : k.Partition}

/-- The summand of the square's restriction indexed by the retained diagram. -/
def value (j : ℕ) (μ : n.Partition) (α : k.Partition) : ℕ :=
  ∑ β : j.Partition, lr μ α β * lr μ α β.conjugate

theorem value_cast (hn : n = k+j) :
    (value j μ α : ℂ) =
      stableHallInner ℂ j (skewSchur j μ α) (skewSchur j μ.conjugate α.conjugate) := by
  subst n
  rw [value, stableHallInner_apply, Nat.cast_sum]
  refine sum_congr rfl fun β _ => ?_
  have he := lr_conjugate μ α β.conjugate
  rw [Nat.Partition.conjugate_conjugate] at he
  rw [skewSchur_repr, skewSchur_repr, he, Nat.cast_mul]

theorem value_transpose (hn : n = k+j) :
    value j μ.conjugate α.conjugate = value j μ α := by
  apply Nat.cast_injective (R := ℂ)
  rw [value_cast hn, value_cast hn, Nat.Partition.conjugate_conjugate,
    Nat.Partition.conjugate_conjugate, stableHallInner_comm]

theorem value_eq_table (hn : n = k+j) (h : Within 2 (ofPartition μ) (ofPartition α)) :
    value j μ α = Nat.card (CommonTable 2 μ μ α) := by
  apply Nat.cast_injective (R := ℂ)
  rw [value_cast hn, skew_pair_table h h hn]

theorem value_ne_zero_le (h : value j μ α ≠ 0) : ofPartition α ≤ ofPartition μ := by
  by_contra hn
  exact h (by simp [value, lr_zero_of_not_le hn])

theorem value_ne_zero_small (hn : n = k+j) (h : value j μ α ≠ 0) (p : Side 2) :
    removed (ofPartition μ) (ofPartition α) p ≤ (j+1)/2 := by
  have hv : (value j μ α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h
  rw [value_cast hn] at hv
  rcases p with ⟨_|_,i⟩
  · exact (skew_half hn hv i).1
  · exact (skew_half hn hv i).2

/-- The inner shapes that meet the Durfee square during removal. -/
abbrev Missing (j : ℕ) (μ : n.Partition) :=
  {α : (n-j).Partition // ofPartition α ≤ ofPartition μ ∧ (1,1) ∉ ofPartition α}

theorem rank_two_of_mem {D A : YoungDiagram} (hr : D.durfeeSize = 2) (h : A ≤ D)
    (ha : (1,1) ∈ A) : A.durfeeSize = 2 := by
  have hi := (A.mk_mem_iff_lt_durfeeSize _).mp ha
  have h₂ : ¬2 < A.durfeeSize := fun hlt =>
    (lt_irrefl 2) (((D.mk_mem_iff_lt_durfeeSize _).mp (h
      ((A.mk_mem_iff_lt_durfeeSize _).mpr hlt))).trans_eq hr)
  omega

open scoped Classical in
theorem hookPair_parts (hj : j < n) (hr : rank μ = 2) (hm : (j+1)/2 ≤ m+1) :
    hookPair μ μ j = ((∑ α : Active m j μ, value j μ α.val) +
      ∑ α : Missing j μ, value j μ α.val : ℕ) := by
  classical
  have hp : hookPair μ μ j = (∑ α : (n-j).Partition, value j μ α : ℕ) := by
    simp only [hookPair_lr μ μ hj, value, Nat.cast_sum, Nat.cast_mul]
  rw [hp]
  apply congrArg Nat.cast
  let P (α : (n-j).Partition) := Intact m (ofPartition μ) (ofPartition α)
  let Q (α : (n-j).Partition) := ofPartition α ≤ ofPartition μ ∧ (1,1) ∉ ofPartition α
  have h₁ := sum_subtype (univ.filter P) (p := P) (F := inferInstance) (by simp) (value j μ)
  have h₂ := sum_subtype (univ.filter Q) (p := Q) (F := inferInstance) (by simp) (value j μ)
  rw [← h₁, ← h₂, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun α _ => ?_
  by_cases hval : value j μ α = 0
  · simp [hval]
  have hle := value_ne_zero_le hval
  by_cases ha : (1,1) ∈ ofPartition α
  · have hP : P α := ⟨hr,rank_two_of_mem hr hle ha, hle,
      fun p => (value_ne_zero_small (by omega) hval p).trans hm⟩
    have hQ : ¬ Q α := fun hq => hq.2 ha
    rw [ite_eq_left hP, ite_eq_right hQ, add_zero]
  · have hP : ¬ P α := fun hp => ha ((mk_mem_iff_lt_durfeeSize _ _).mpr
      (by rw [hp.inner]; decide))
    have hQ : Q α := ⟨hle,ha⟩
    rw [ite_eq_right hP, ite_eq_left hQ, zero_add]

end HookLean.Young.Loss
