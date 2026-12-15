import HookMathlib.RestrictionFlowBridge

/-!
# The positive flow formula

The first row diagonal can be absent or present once. Splitting on this
choice removes the factor `1+t` from the full-flow series, so the two-hook
recurrence gives each individual multiplicity. These finite coefficient
sets work at every degree in the range of Proposition 7.2.
-/

noncomputable section
namespace HookLean.Young
open TauCeti Finset

variable {r j n : ℕ} {δ : Side r → ℤ}

namespace Flow

private def first (hr : 0 < r) : Side r := (false,⟨0,hr⟩)

private theorem first_zero (hr : 0 < r) (F : Flow r j δ) :
    F.val (first hr,first hr) = 0 := F.property.2 _ rfl rfl

private def bump (d : Side r) (M : Side r × Side r → ℕ) (c : Side r × Side r) :=
  M c + if c = (d,d) then 1 else 0

private theorem bump_row (d : Side r) (M : Side r × Side r → ℕ) (p : Side r) :
    rowSum (bump d M) p = rowSum M p + if p = d then 1 else 0 := by
  simp only [rowSum, bump, sum_add_distrib, Prod.mk.injEq]
  by_cases h : p = d <;> simp [h]

private theorem bump_col (d : Side r) (M : Side r × Side r → ℕ) (p : Side r) :
    colSum (bump d M) p = colSum M p + if p = d then 1 else 0 := by
  simp only [colSum, bump, sum_add_distrib, Prod.mk.injEq]
  by_cases h : p = d <;> simp [h]

private theorem bump_flow_iff (d : Side r) {M : Side r × Side r → ℕ} (h : M (d,d) = 0) :
    IsFlow (j+1) δ (bump d M) ↔ IsFlow j δ M := by
  have ht : ∑ p, rowSum (bump d M) p = ∑ p, rowSum M p + 1 := by
    simp [bump_row, sum_add_distrib]
  have hd (p : Side r) : (rowSum (bump d M) p : ℤ) - colSum (bump d M) p =
      (rowSum M p : ℤ) - colSum M p := by
    rw [bump_row, bump_col]
    omega
  constructor
  · intro hf
    refine ⟨Nat.add_right_cancel (ht.symm.trans hf.total), fun p => (hd p).symm.trans (hf.div p),
      fun p q hpq => ?_⟩
    exact (Nat.le_add_right _ _).trans (hf.cap p q hpq)
  · intro hf
    refine ⟨by rw [ht,hf.total], fun p => (hd p).trans (hf.div p), fun p q hpq => ?_⟩
    unfold bump
    split
    · rename_i he
      rw [he,h]
    · rw [add_zero]
      exact hf.cap _ _ hpq

private def assemble (hr : 0 < r) :
    Flow r (j+1) δ ⊕ Flow r j δ → FullFlow r (j+1) δ
  | .inl F => ⟨F.val, F.property.1⟩
  | .inr F => ⟨bump (first hr) F.val, (bump_flow_iff _ (first_zero hr F)).mpr F.property.1⟩

private theorem assemble_inj (hr : 0 < r) : Function.Injective (assemble (j := j) (δ := δ) hr) := by
  rintro (F|F) (G|G) he
  · exact congrArg Sum.inl (Subtype.ext (congrArg (fun X : FullFlow r (j+1) δ => X.val) he))
  · have h := congrArg (fun X : FullFlow r (j+1) δ => X.val (first hr,first hr)) he
    simp [assemble, bump, first_zero] at h
  · have h := congrArg (fun X : FullFlow r (j+1) δ => X.val (first hr,first hr)) he
    simp [assemble, bump, first_zero] at h
  · apply congrArg Sum.inr
    refine Subtype.ext (funext fun p => ?_)
    have h := congrArg (fun X : FullFlow r (j+1) δ => X.val p) he
    simpa [assemble, bump] using h

private theorem assemble_surj (hr : 0 < r) :
    Function.Surjective (assemble (j := j) (δ := δ) hr) := by
  intro F
  let d := first hr
  have uniq (p : Side r) (hp : p.1 = false) (h0 : p.2.val = 0) : p = d :=
    Prod.ext hp (Fin.ext h0)
  by_cases hz : F.val (d,d) = 0
  · exact ⟨.inl ⟨F.val, F.property, fun p hp h0 => by rw [uniq p hp h0, hz]⟩, rfl⟩
  · have ho : F.val (d,d) = 1 := by have := F.property.cap d d rfl; omega
    let M (c : Side r × Side r) := if c = (d,d) then 0 else F.val c
    have hM : M (d,d) = 0 := ite_eq_left rfl
    have he : bump d M = F.val := by
      funext c
      by_cases hc : c = (d,d) <;> simp [bump, M, hc, ho]
    have hf : IsFlow j δ M := (bump_flow_iff d hM).mp (by rw [he]; exact F.property)
    refine ⟨.inr ⟨M,hf,fun p hp h0 => by rw [uniq p hp h0, hM]⟩, Subtype.ext he⟩

/-- Restoring the first diagonal amounts to a binary choice. -/
def diagonalEquiv (hr : 0 < r) (j : ℕ) (δ : Side r → ℤ) :
    Flow r (j+1) δ ⊕ Flow r j δ ≃ FullFlow r (j+1) δ :=
  Equiv.ofBijective (assemble hr) ⟨assemble_inj hr, assemble_surj hr⟩

theorem card_zero (r : ℕ) (δ : Side r → ℤ) :
    Nat.card (FullFlow r 0 δ) = Nat.card (Flow r 0 δ) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun M => ⟨fun h => ⟨h,fun p _ _ => ?_⟩, And.left⟩
  exact Nat.eq_zero_of_le_zero (h.le_total _)

theorem card_succ (hr : 0 < r) (j : ℕ) (δ : Side r → ℤ) :
    Nat.card (FullFlow r (j+1) δ) = Nat.card (Flow r (j+1) δ) + Nat.card (Flow r j δ) := by
  rw [← Nat.card_congr (diagonalEquiv hr j δ), Nat.card_sum]

end Flow

private theorem divide_hookPair (μ ν : n.Partition) (hj : j < n) (hr : 0 < r)
    (h : ∀ k ≤ j, hookPair μ ν k = Nat.card (FullFlow r k δ)) :
    kronecker μ ν (hookPartition n j hj) = Nat.card (Flow r j δ) := by
  suffices he : hookValue μ ν j = Nat.card (Flow r j δ) by
    simpa only [hookValue, hj, ↓reduceDIte, Nat.cast_inj] using he
  induction j with
  | zero => rw [← hookPair_zero, h _ le_rfl, Flow.card_zero]
  | succ j ih =>
    have hp := h (j+1) le_rfl
    rw [hookPair_succ, Flow.card_succ hr, Nat.cast_add,
      ih (by omega) (fun k hk => h k (by omega))] at hp
    exact add_right_cancel hp

/-- **Proposition 7.2**, the positive flow coefficient for separated diagrams. -/
theorem hook_flow (μ ν : n.Partition) (hj : j < n)
    (hμ : Separated r j μ) (hν : Separated r j ν) :
    kronecker μ ν (hookPartition n j hj) = Nat.card (Flow r j (delta r μ ν)) := by
  refine divide_hookPair μ ν hj (hμ.rank ▸ rank_pos μ (by omega)) fun k hk => ?_
  exact hookPair_full μ ν (by omega) (hμ.mono hk) (hν.mono hk)

/-- **Proposition 7.2**, including the improved separation bound for a square. -/
theorem hook_flow_self (μ : n.Partition) (hj : j < n) (hμ : Separated r ((j+1)/2) μ) :
    kronecker μ μ (hookPartition n j hj) = Nat.card (Flow r j 0) := by
  refine divide_hookPair μ μ hj (hμ.rank ▸ rank_pos μ (by omega)) fun k hk => ?_
  exact hookPair_full_self μ (by omega) (hμ.mono (by omega))

end HookLean.Young
