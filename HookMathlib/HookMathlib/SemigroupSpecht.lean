import HookMathlib.SemigroupWords
import HookMathlib.Kronecker

/-!
# Kronecker coefficients as dimensions of polynomial spaces

Embed the tensor product of three rational Specht modules into the
permutation module on triples of tabloids. Taking the orbit polynomial
gives a space of dimension `Young.kronecker`. The character average
identifies the rational invariant dimension with the complex multiplicity.
-/

noncomputable section
namespace HookLean.Semigroup
open Module TauCeti YoungDiagram Equiv Representation
open scoped TensorProduct

private theorem map_inj {U V W Z : Type} [AddCommGroup U] [Module ℚ U]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    [AddCommGroup Z] [Module ℚ Z] {f : U →ₗ[ℚ] V} {g : W →ₗ[ℚ] Z}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    Function.Injective (TensorProduct.map f g) := by
  obtain ⟨a,ha⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  obtain ⟨b,hb⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hg)
  intro x y h
  have he := congrArg (TensorProduct.map a b) h
  rwa [TensorProduct.map_map, TensorProduct.map_map, ha, hb, TensorProduct.map_id] at he

variable {n : ℕ} (μ ν ξ : Nat.Partition n)

/-- Tabloid module and Specht subspace, with the same labeling as Tau Ceti. -/
abbrev PermutationSpace := (permutationModule (R := ℚ) (shapePartition (ofPartition μ))).V
abbrev SpechtSpace := (spechtModule (R := ℚ) μ).V

def incl : SpechtSpace μ →ₗ[ℚ] PermutationSpace μ :=
  (spechtSubrepresentation (R := ℚ) (ofPartition μ)).toSubmodule.subtype

theorem incl_inj : Function.Injective (incl μ) := Submodule.injective_subtype _

def tabBasis : Basis (Tab (ofPartition μ)) ℚ (PermutationSpace μ) :=
  permutationModuleBasis _

def action (g : Perm (Fin n)) : PermutationSpace μ →ₗ[ℚ] PermutationSpace μ :=
  (permutationModule (R := ℚ) (shapePartition (ofPartition μ))).ρ ((label μ).permCongr g)

theorem action_basis (g : Perm (Fin n)) (x : Tab (ofPartition μ)) :
    action μ g (tabBasis μ x) = tabBasis μ (move μ g x) :=
  Representation.ofMulAction_single _ _ _

theorem action_incl (g : Perm (Fin n)) :
    (incl μ).comp ((spechtModule (R := ℚ) μ).ρ g) = (action μ g).comp (incl μ) := rfl

abbrev Ambient :=
  PermutationSpace μ ⊗[ℚ] (PermutationSpace ν ⊗[ℚ] PermutationSpace ξ)

abbrev Triple :=
  SpechtSpace μ ⊗[ℚ] (SpechtSpace ν ⊗[ℚ] SpechtSpace ξ)

def rep : Representation ℚ (Perm (Fin n)) (Triple μ ν ξ) :=
  tprod (spechtModule (R := ℚ) μ).ρ
    (tprod (spechtModule (R := ℚ) ν).ρ (spechtModule (R := ℚ) ξ).ρ)

def embed : Triple μ ν ξ →ₗ[ℚ] Ambient μ ν ξ :=
  TensorProduct.map (incl μ) (TensorProduct.map (incl ν) (incl ξ))

def basis : Basis (Tabs μ ν ξ) ℚ (Ambient μ ν ξ) :=
  (tabBasis μ).tensorProduct ((tabBasis ν).tensorProduct (tabBasis ξ))

theorem basis_apply (x : Tabs μ ν ξ) :
    basis μ ν ξ x = tabBasis μ x.1 ⊗ₜ[ℚ] (tabBasis ν x.2.1 ⊗ₜ[ℚ] tabBasis ξ x.2.2) := by
  rcases x with ⟨x,y,z⟩
  rw [basis, Basis.tensorProduct_apply, Basis.tensorProduct_apply]

def model : OrbitModel (rep μ ν ξ) (embed μ ν ξ) (basis μ ν ξ) (counts μ ν ξ) where
  injective := map_inj (incl_inj μ) (map_inj (incl_inj ν) (incl_inj ξ))
  act g := TensorProduct.map (action μ g) (TensorProduct.map (action ν g) (action ξ g))
  perm := permute μ ν ξ
  pinj := permute_inj μ ν ξ
  basis := by
    intro g x
    simp only [basis_apply, permute, TensorProduct.map_tmul, action_basis]
  intertwine := by
    intro g u
    simp only [rep, embed, Representation.tprod_apply, TensorProduct.map_map, ← TensorProduct.map_comp,
      action_incl]
  constant := counts_permute μ ν ξ
  complete := counts_complete μ ν ξ

/-- Polynomial map on triples of arbitrary Specht vectors. -/
def polynomial : Triple μ ν ξ →ₗ[ℚ] Poly :=
  (record (basis μ ν ξ) (counts μ ν ξ)).comp (embed μ ν ξ)

def space : Submodule ℚ Poly := LinearMap.range (polynomial μ ν ξ)

instance : Module.Finite ℚ (space μ ν ξ) := by
  unfold space
  infer_instance

theorem invariant_dimension :
    finrank ℚ (rep μ ν ξ).invariants = Young.kronecker μ ν ξ := by
  have hn : (Nat.card (Perm (Fin n)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ := invertibleOfNonzero hn
  apply Nat.cast_injective (R := ℚ)
  rw [← card_inv_mul_sum_char_eq_finrank]
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  have h := congrArg (Int.cast (R := ℚ)) (Young.specht_product_sum μ ν ξ)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, spechtChar_cast, mul_assoc] at h
  simpa only [rep, char_tensor, Pi.mul_apply, FDRep.character_ρ, Nat.card_perm, Nat.card_fin]
    using h

theorem space_dimension : finrank ℚ (space μ ν ξ) = Young.kronecker μ ν ξ := by
  let _ := Fintype.ofFinite (Tabs μ ν ξ)
  exact (model μ ν ξ).finrank.trans (invariant_dimension μ ν ξ)

end HookLean.Semigroup
