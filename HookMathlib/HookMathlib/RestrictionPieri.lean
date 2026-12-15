import HookMathlib.RestrictionTablePieri

/-!
# Iterated Pieri between separated diagrams

Test the skew Schur function against a product of complete and elementary
functions. The first strip records one column of a matrix; induction on
the active columns counts all fillings with the signed capacities.
-/

noncomputable section
namespace HookLean.Young
open TauCeti TauCeti.SymmetricFunction YoungDiagram Finset

variable {r n m : ℕ} {μ : n.Partition} {α : m.Partition}
  {J : Type} [Fintype J] {t : J → Bool} {v : J → ℕ}

/-- Take a specified Schur coefficient, in the full graded ring. -/
def schurCoeff (μ : n.Partition) : SymmetricFunction ℂ →+ ℂ where
  toFun F := (stableSchurBasis ℂ n).repr (F n) μ
  map_zero' := by simp
  map_add' _ _ := by simp

def schurTerm (μ : n.Partition) : SymmetricFunction ℂ :=
  DirectSum.of _ n (stableSchur ℂ μ)

def stripFactor (b : Bool) (d : ℕ) : SymmetricFunction ℂ :=
  if b then DirectSum.of _ d (stableEsymm ℂ d) else DirectSum.of _ d (stableHsymm ℂ d)

open scoped Classical in
private theorem schurCoeff_single (μ : n.Partition) (α : m.Partition) :
    schurCoeff μ (schurTerm α) = if ofPartition α = ofPartition μ then 1 else 0 := by
  change (stableSchurBasis ℂ n).repr ((schurTerm α) n) μ = _
  unfold schurTerm
  by_cases h : n = m
  · subst m
    rw [DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
      Finsupp.single_apply, ofPartition_injective.eq_iff]
    split_ifs <;> rfl
  · have he : ofPartition α ≠ ofPartition μ :=
      fun e => h (by simpa only [card_ofPartition] using congrArg YoungDiagram.card e.symm)
    rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero, Finsupp.zero_apply, ite_eq_right he]

open scoped Classical in
private theorem pieri (α : m.Partition) (b : Bool) (q : ℕ) :
    schurTerm α * stripFactor b q =
      ∑ γ : (m+q).Partition with Strip b (ofPartition γ) (ofPartition α), schurTerm γ := by
  rw [mul_comm]
  cases b
  · exact of_stableHsymm_mul_of_stableSchur (R := ℂ) α q
  · exact of_stableEsymm_mul_of_stableSchur (R := ℂ) α q

omit [Fintype J] in
private theorem pieri_zero (μ : n.Partition) (t : J → Bool) (v : J → ℕ) (U : Finset J)
    (h : ¬ofPartition α ≤ ofPartition μ) :
    schurCoeff μ (schurTerm α * ∏ i ∈ U, stripFactor (t i) (v i)) = 0 := by
  classical
  induction U using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty, mul_one, schurCoeff_single, ite_eq_right (fun e => h e.le)]
  | @insert k U hk ih =>
    rw [prod_insert hk, ← mul_assoc, pieri, sum_mul, map_sum]
    refine sum_eq_zero fun γ hγ => ih ?_
    exact fun hle => h ((mem_filter.mp hγ).2.le.trans hle)

open scoped Classical in
private theorem empty_table {D A : YoungDiagram} (h : Within r D A) (t : J → Bool) (v : J → ℕ) :
    Nat.card (StripTable r D A t v ∅) = if A = D then 1 else 0 := by
  split
  · subst A
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, ?_⟩, ?_⟩
    · exact ⟨by simp [rowSum, removed], by simp, by simp, by simp⟩
    · intro M
      exact Subtype.ext (funext fun ⟨p,i⟩ => M.property.off p i (notMem_empty _))
  · rename_i hne
    refine @Nat.card_of_isEmpty _ ?_
    refine ⟨fun M => hne (eq_of_line_eq h.inner_rank h.rank fun p => ?_)⟩
    have he := M.property.rows p
    have hz (i : J) := M.property.off p i (notMem_empty _)
    simp only [rowSum, hz, sum_const_zero, removed] at he
    have := line_mono h.le p
    omega

/-- Between separated diagrams the coefficient is the number of matrices
with row sums the removed lengths and column sums the sizes of the strips. -/
theorem pieri_table (h : Within r (ofPartition μ) (ofPartition α))
    (t : J → Bool) (v : J → ℕ) (U : Finset J) :
    schurCoeff μ (schurTerm α * ∏ i ∈ U, stripFactor (t i) (v i)) =
      Nat.card (StripTable r (ofPartition μ) (ofPartition α) t v U) := by
  classical
  induction U using Finset.induction_on generalizing m with
  | empty =>
    rw [prod_empty, mul_one, schurCoeff_single, empty_table h]
    split <;> simp
  | @insert k U hk ih =>
    let P (γ : (m + v k).Partition) :=
      Strip (t k) (ofPartition γ) (ofPartition α) ∧ ofPartition γ ≤ ofPartition μ
    let f (γ : (m + v k).Partition) :=
      schurCoeff μ (schurTerm γ * ∏ i ∈ U, stripFactor (t i) (v i))
    rw [prod_insert hk, ← mul_assoc, pieri, sum_mul, map_sum,
      ← Nat.card_congr (StripTable.joinEquiv h t v hk), Nat.card_sigma, Nat.cast_sum]
    refine Eq.trans (b := ∑ γ ∈ univ.filter P, f γ) ?_ ?_
    · rw [sum_filter, sum_filter]
      refine sum_congr rfl fun γ _ => ?_
      by_cases hle : ofPartition γ ≤ ofPartition μ
      · simp only [hle, and_true, f]
      · simp only [hle, and_false, ↓reduceIte, pieri_zero μ t v U hle, ite_self]
    · rw [sum_subtype _ (p := P) (by simp) f]
      refine sum_congr rfl fun γ _ => ?_
      exact ih (h.middle γ.property.1.le γ.property.2)

end HookLean.Young
