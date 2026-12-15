import HookMathlib.SemigroupSpecht

/-!
# Polytabloid generators for the polynomial space

The defining span of each Specht module gives a spanning family indexed
by triples of tableaux. Its orbit polynomial is a signed sum over the
three column groups.
-/

noncomputable section
namespace HookLean.Semigroup
open TauCeti YoungTableau YoungDiagram Equiv MvPolynomial
open scoped TensorProduct
attribute [local instance] YoungTableau.decidablePredMemColSubgroup

variable {n : ℕ} (μ ν ξ : Nat.Partition n)

abbrev Tableaux := YoungTableau (ofPartition μ) × YoungTableau (ofPartition ν) ×
  YoungTableau (ofPartition ξ)

/-- Polynomial of three polytabloids. -/
def generator (s : Tableaux μ ν ξ) : Poly :=
  record (basis μ ν ξ) (counts μ ν ξ)
    (s.1.polytabloid ⊗ₜ[ℚ] (s.2.1.polytabloid ⊗ₜ[ℚ] s.2.2.polytabloid))

private theorem range_incl :
    LinearMap.range (incl μ) =
      Submodule.span ℚ (Set.range (polytabloid (R := ℚ) (μ := ofPartition μ))) :=
  Submodule.range_subtype _

theorem space_span :
    space μ ν ξ = Submodule.span ℚ (Set.range (generator μ ν ξ)) := by
  rw [space, polynomial, LinearMap.range_comp, embed, TensorProduct.range_map,
    TensorProduct.range_map, range_incl, range_incl, range_incl,
    Submodule.map₂_span_span, Submodule.map₂_span_span, Set.image2_range,
    Set.image2_range, Submodule.map_span, ← Set.range_comp]
  rfl

theorem generator_mem (s : Tableaux μ ν ξ) : generator μ ν ξ s ∈ space μ ν ξ := by
  rw [space_span]
  exact Submodule.subset_span ⟨s,rfl⟩

variable {μ ν ξ}

abbrev Columns (s : Tableaux μ ν ξ) := colSubgroup s.1 × colSubgroup s.2.1 × colSubgroup s.2.2

def moved (s : Tableaux μ ν ξ) (p : Columns s) : Tabs μ ν ξ :=
  (p.1.val • s.1.tabloid, p.2.1.val • s.2.1.tabloid, p.2.2.val • s.2.2.tabloid)

def parity (s : Tableaux μ ν ξ) (p : Columns s) : ℚ :=
  ((Perm.sign p.1.val : ℤ) : ℚ) *
    (((Perm.sign p.2.1.val : ℤ) : ℚ) * ((Perm.sign p.2.2.val : ℤ) : ℚ))

def signedMonomial (s : Tableaux μ ν ξ) (p : Columns s) : Poly :=
  MvPolynomial.monomial (counts μ ν ξ (moved s p)) (parity s p)

private theorem polytabloid_tabs (t : YoungTableau (ofPartition μ)) :
    t.polytabloid (R := ℚ) =
      ∑ p : colSubgroup t, ((Perm.sign p.val : ℤ) : ℚ) • tabBasis μ (p.val • t.tabloid) :=
  polytabloid_eq_sum t

private theorem record_tabs (x : Tab (ofPartition μ)) (y : Tab (ofPartition ν))
    (z : Tab (ofPartition ξ)) :
    record (basis μ ν ξ) (counts μ ν ξ)
      (tabBasis μ x ⊗ₜ[ℚ] (tabBasis ν y ⊗ₜ[ℚ] tabBasis ξ z)) =
        MvPolynomial.monomial (counts μ ν ξ (x,y,z)) 1 := by
  rw [← basis_apply μ ν ξ (x,y,z), record_basis]

private theorem two_polytabloids (u : YoungTableau (ofPartition ν))
    (v : YoungTableau (ofPartition ξ)) :
    u.polytabloid ⊗ₜ[ℚ] v.polytabloid =
      ∑ q : colSubgroup u, ∑ r : colSubgroup v,
        (((Perm.sign q.val : ℤ) : ℚ) • tabBasis ν (q.val • u.tabloid)) ⊗ₜ[ℚ]
          (((Perm.sign r.val : ℤ) : ℚ) • tabBasis ξ (r.val • v.tabloid)) := by
  rw [polytabloid_tabs, TensorProduct.sum_tmul, polytabloid_tabs]
  simp only [TensorProduct.tmul_sum]

theorem generator_eq_sum (s : Tableaux μ ν ξ) :
    generator μ ν ξ s = ∑ p : Columns s, signedMonomial s p := by
  rw [generator, two_polytabloids, polytabloid_tabs, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum,
    TensorProduct.smul_tmul_smul, map_sum, map_smul, record_tabs,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one, Fintype.sum_prod_type,
    signedMonomial, moved, parity]

end HookLean.Semigroup
