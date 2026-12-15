import HookMathlib.SemigroupColumns
import HookMathlib.SemigroupGenerators
import HookMathlib.SemigroupDefs

/-!
# Multiplication of orbit polynomials

The same first and second sets of labels are used in all three tableaux.
Hence simultaneous row counts add under concatenation. Joining the
column permutations multiplies their three signs. Each term of the
product occurs once with the required sign.
-/

noncomputable section
namespace HookLean.Semigroup
open TauCeti YoungTableau YoungDiagram Equiv
attribute [local instance] YoungTableau.decidablePredMemColSubgroup

variable {n m : ℕ} {μ ν ξ : Nat.Partition n} {α β γ : Nat.Partition m}
  {ρ σ τ : Nat.Partition (n+m)}

/-- Reconcile the label sizes of all three diagrams with the canonical
split of `Fin (n+m)`. -/
def splitLabels (μ : Nat.Partition n) (α : Nat.Partition m) (ρ : Nat.Partition (n+m)) :
    LabelSplit (ofPartition μ) (ofPartition α) (ofPartition ρ) :=
  (Equiv.sumCongr (label μ).symm (label α).symm).trans (finSumFinEquiv.trans (label ρ))

private theorem label_left (i : Fin n) :
    label ρ (finSumFinEquiv (.inl i)) = splitLabels μ α ρ (.inl (label μ i)) := by
  simp [splitLabels]

private theorem label_right (j : Fin m) :
    label ρ (finSumFinEquiv (.inr j)) = splitLabels μ α ρ (.inr (label α j)) := by
  simp [splitLabels]

/-- Concatenate the three tableaux using one common split of the labels. -/
structure Aligned (s : Tableaux μ ν ξ) (t : Tableaux α β γ) (u : Tableaux ρ σ τ) : Prop where
  first : Joined (splitLabels μ α ρ) s.1 t.1 u.1
  second : Joined (splitLabels ν β σ) s.2.1 t.2.1 u.2.1
  third : Joined (splitLabels ξ γ τ) s.2.2 t.2.2 u.2.2

theorem exists_aligned (hμ : Adds μ α ρ) (hν : Adds ν β σ) (hξ : Adds ξ γ τ)
    (s : Tableaux μ ν ξ) (t : Tableaux α β γ) :
    ∃ u : Tableaux ρ σ τ, Aligned s t u := by
  obtain ⟨a,ha⟩ := exists_joined hμ (splitLabels μ α ρ) s.1 t.1
  obtain ⟨b,hb⟩ := exists_joined hν (splitLabels ν β σ) s.2.1 t.2.1
  obtain ⟨c,hc⟩ := exists_joined hξ (splitLabels ξ γ τ) s.2.2 t.2.2
  exact ⟨(a,b,c),ha,hb,hc⟩

namespace Aligned
variable {s : Tableaux μ ν ξ} {t : Tableaux α β γ} {u : Tableaux ρ σ τ}
  (h : Aligned s t u)

def columns : Columns s × Columns t ≃ Columns u :=
  (prodProdProdComm _ _ _ _).trans (prodCongr h.first.colEquiv
    ((prodProdProdComm _ _ _ _).trans (prodCongr h.second.colEquiv h.third.colEquiv)))

theorem columns_apply (x : Columns s × Columns t) :
    h.columns x =
      (h.first.colEquiv (x.1.1,x.2.1), h.second.colEquiv (x.1.2.1,x.2.2.1),
        h.third.colEquiv (x.1.2.2,x.2.2.2)) := rfl

theorem sign_mul (x : Columns s × Columns t) :
    parity u (h.columns x) = parity s x.1 * parity t x.2 := by
  simp only [parity, h.columns_apply, h.first.sign, h.second.sign, h.third.sign]
  ac_rfl

theorem left_colors (x : Columns s × Columns t) (i : Fin n) :
    colors ρ σ τ (moved u (h.columns x)) (finSumFinEquiv (.inl i)) =
      colors μ ν ξ (moved s x.1) i := by
  simp only [colors, moved, word, h.columns_apply, label_left (μ := μ) (α := α) (ρ := ρ),
    label_left (μ := ν) (α := β) (ρ := σ), label_left (μ := ξ) (α := γ) (ρ := τ),
    h.first.left_word, h.second.left_word, h.third.left_word]

theorem right_colors (x : Columns s × Columns t) (j : Fin m) :
    colors ρ σ τ (moved u (h.columns x)) (finSumFinEquiv (.inr j)) =
      colors α β γ (moved t x.2) j := by
  simp only [colors, moved, word, h.columns_apply, label_right (μ := μ) (α := α) (ρ := ρ),
    label_right (μ := ν) (α := β) (ρ := σ), label_right (μ := ξ) (α := γ) (ρ := τ),
    h.first.right_word, h.second.right_word, h.third.right_word]

theorem counts_add (x : Columns s × Columns t) :
    counts ρ σ τ (moved u (h.columns x)) =
      counts μ ν ξ (moved s x.1) + counts α β γ (moved t x.2) := by
  unfold counts
  rw [← Equiv.sum_comp (finSumFinEquiv (m := n) (n := m)), Fintype.sum_sum_type]
  simp only [h.left_colors, h.right_colors]

theorem term_mul (x : Columns s × Columns t) :
    signedMonomial s x.1 * signedMonomial t x.2 = signedMonomial u (h.columns x) := by
  rw [signedMonomial, signedMonomial, signedMonomial, MvPolynomial.monomial_mul_monomial,
    h.sign_mul, h.counts_add]

include h in
theorem generator_mul :
    generator μ ν ξ s * generator α β γ t = generator ρ σ τ u := by
  rw [generator_eq_sum, generator_eq_sum, generator_eq_sum, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type (fun x : Columns s × Columns t =>
    signedMonomial s x.1 * signedMonomial t x.2)]
  exact Fintype.sum_equiv h.columns _ _ h.term_mul

end Aligned

theorem space_mul (hμ : Adds μ α ρ) (hν : Adds ν β σ) (hξ : Adds ξ γ τ) :
    ∀ x ∈ space μ ν ξ, ∀ y ∈ space α β γ, x*y ∈ space ρ σ τ := by
  apply (Submodule.map₂_le (f := LinearMap.mul ℚ Poly)).mp
  rw [space_span μ ν ξ, space_span α β γ, Submodule.map₂_span_span, Set.image2_range,
    Submodule.span_le]
  rintro _ ⟨⟨s,t⟩,rfl⟩
  obtain ⟨u,hu⟩ := exists_aligned hμ hν hξ s t
  change generator μ ν ξ s * generator α β γ t ∈ space ρ σ τ
  rw [hu.generator_mul]
  exact generator_mem ρ σ τ u

end HookLean.Semigroup
