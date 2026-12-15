import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# The support of a product of complete and elementary symmetric functions

With `a` horizontal and `b` vertical strips, every resulting diagram has
row `a` of length at most `b`, using zero-based indices. We apply Pieri
one block at a time. The order of the two kinds of strips is immaterial.
-/

noncomputable section
namespace HookLean.Young

open TauCeti TauCeti.SymmetricFunction YoungDiagram

/-- Finite sums of Schur functions whose index misses the cell `(a,b)`. -/
private inductive InHook (a b : ℕ) : SymmetricFunction ℂ → Prop where
  | zero : InHook a b 0
  | add {F G} : InHook a b F → InHook a b G → InHook a b (F + G)
  | schur {n : ℕ} (μ : n.Partition) (hμ : (ofPartition μ).rowLen a ≤ b) :
      InHook a b (DirectSum.of _ n (stableSchur ℂ μ))

namespace InHook

variable {a b n : ℕ} {F : SymmetricFunction ℂ}

private theorem sum {ι : Type*} (U : Finset ι) (f : ι → SymmetricFunction ℂ)
    (h : ∀ i ∈ U, InHook a b (f i)) : InHook a b (∑ i ∈ U, f i) := by
  classical
  induction U using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem one : InHook 0 0 1 := by
  have h : (ofPartition (Nat.Partition.indiscrete 0)).rowLen 0 ≤ 0 := by
    simp [rowLen_ofPartition]
  simpa only [stableSchur_indiscrete, stableHsymm_zero, of_stableSymmetricOne]
    using (schur _ h : InHook 0 0 _)

private theorem horizontal (m : ℕ) (hf : InHook a b F) :
    InHook (a+1) b (DirectSum.of _ m (stableHsymm ℂ m) * F) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | add _ _ hf hg => rw [mul_add]; exact add hf hg
  | schur μ hμ =>
    classical
    rw [of_stableHsymm_mul_of_stableSchur]
    refine sum _ _ fun ν hν => schur ν ?_
    exact ((Finset.mem_filter.mp hν).2.rowLen_succ_le a).trans hμ

private theorem vertical (m : ℕ) (hf : InHook a b F) :
    InHook a (b+1) (DirectSum.of _ m (stableEsymm ℂ m) * F) := by
  induction hf with
  | zero => rw [mul_zero]; exact zero
  | add _ _ hf hg => rw [mul_add]; exact add hf hg
  | schur μ hμ =>
    classical
    rw [of_stableEsymm_mul_of_stableSchur]
    refine sum _ _ fun ν hν => schur ν ?_
    exact ((Finset.mem_filter.mp hν).2.rowLen_le_succ a).trans (Nat.succ_le_succ hμ)

private theorem prod {I : Type} (U : Finset I) (s : I → Bool) (r : I → ℕ) :
    InHook (∑ i ∈ U, if s i then 0 else 1) (∑ i ∈ U, if s i then 1 else 0)
      (∏ i ∈ U, if s i then DirectSum.of _ (r i) (stableEsymm ℂ (r i))
        else DirectSum.of _ (r i) (stableHsymm ℂ (r i))) := by
  classical
  induction U using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty]; exact one
  | @insert i U hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    cases hs : s i
    · simpa only [Bool.false_eq_true, ↓reduceIte, zero_add, add_comm] using horizontal (r i) ih
    · simpa only [↓reduceIte, zero_add, add_comm] using vertical (r i) ih

private theorem coeff_zero (ν : n.Partition) (hν : b < (ofPartition ν).rowLen a)
    (hf : InHook a b F) : (stableSchurBasis ℂ n).repr (F n) ν = 0 := by
  induction hf with
  | zero => simp
  | add _ _ hf hg => simp [hf, hg]
  | @schur m μ hμ =>
    by_cases h : n = m
    · subst m
      have hne : ν ≠ μ := by intro he; rw [he] at hν; omega
      rw [DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hne]
    · rw [DirectSum.of_eq_of_ne _ _ _ h]
      simp

end InHook

/-- A product with one horizontal or vertical strip per block has zero
Schur coefficient outside the hook given by the numbers of the two kinds. -/
theorem strip_product_vanishes {I : Type} [Fintype I] {n : ℕ} (s : I → Bool) (r : I → ℕ)
    (ν : n.Partition)
    (hν : (∑ i, if s i then 1 else 0) <
      (ofPartition ν).rowLen (∑ i, if s i then 0 else 1)) :
    (stableSchurBasis ℂ n).repr
      ((∏ i, if s i then DirectSum.of _ (r i) (stableEsymm ℂ (r i))
        else DirectSum.of _ (r i) (stableHsymm ℂ (r i)) : SymmetricFunction ℂ) n) ν = 0 :=
  InHook.coeff_zero ν hν (InHook.prod _ s r)

end HookLean.Young
