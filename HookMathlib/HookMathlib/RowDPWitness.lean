import HookMathlib.RowDPWeights

/-!
# Eliminate the sign-block choices

For given permutations and matrix, there is at most one pair of choices.
Summing it out leaves just the constraints tested by the row algorithm.
-/

noncomputable section
namespace HookLean.RowDP

open Hooks Polynomial
variable {d e n : ℕ}

def Valid (u : Coordinates d) (v : Coordinates e) (σ : Perm d) (τ : Perm e)
    (M : BoundedTable d e n) : Prop :=
  total (entries M) = n ∧ Fits u σ (rows (entries M)) ∧ Fits v τ (cols (entries M))

instance (u : Coordinates d) (v : Coordinates e) (σ : Perm d) (τ : Perm e)
    (M : BoundedTable d e n) : Decidable (Valid u v σ τ M) := by
  unfold Valid
  infer_instance

private theorem mem_iff (u : Coordinates d) (v : Coordinates e)
    (σ : Perm d) (τ : Perm e) (M : BoundedTable d e n)
    (k : Fin d → Fin (n+1)) (l : Fin e → Fin (n+1)) :
    ((σ,k),(τ,l),M) ∈ witnesses n u v ↔
      Valid u v σ τ M ∧ k = recover n (rows (entries M)) ∧ l = recover n (cols (entries M)) := by
  rw [mem_witnesses]
  have htab : table ((σ,k),(τ,l),M) = entries M := rfl
  rw [htab, Valid]
  by_cases ht : total (entries M) = n
  · have hr := allowed_iff u σ k (rows (entries M)) (fun i => (row_le _ i).trans ht.le)
    have hc := allowed_iff v τ l (cols (entries M)) (fun j => (col_le _ j).trans ht.le)
    tauto
  · simp [ht]

private theorem sum_order {A : Type*} [AddCommMonoid A] (f : Witness d e n → A) :
    (∑ x, f x) = ∑ σ : Perm d, ∑ τ : Perm e, ∑ M : BoundedTable d e n,
      ∑ k, ∑ l, f ((σ,k),(τ,l),M) := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.sum_comm (γ := BoundedTable d e n)]

/-- Group the signed witness sum by the two permutations and the matrix. -/
theorem group_witnesses (n : ℕ) (u : Coordinates d) (v : Coordinates e) :
    (∑ x ∈ witnesses n u v, C (epsilon u v x) * ∏ p, factor p (table x p)) =
      ∑ σ : Perm d, ∑ τ : Perm e, C (fixedSign u σ * fixedSign v τ) *
        ∑ M : BoundedTable d e n, if Valid u v σ τ M then weight M else 0 := by
  classical
  calc
    _ = ∑ x : Witness d e n, if x ∈ witnesses n u v
        then C (fixedSign u x.1.1 * fixedSign v x.2.1.1) * weight x.2.2 else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun x hx => witness_weight u v hx
    _ = _ := by
      rw [sum_order]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      rw [Fintype.sum_eq_single (recover n (rows (entries M)))]
      · rw [Fintype.sum_eq_single (recover n (cols (entries M)))]
        · by_cases hv : Valid u v σ τ M <;> simp [mem_iff, hv]
        · intro l hl
          simp [mem_iff, hl]
      · intro k hk
        simp [mem_iff, hk]

end HookLean.RowDP
