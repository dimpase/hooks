import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RepresentationTheory.Character
import Mathlib.Data.Rat.Cast.CharZero

/-!
# Orbit polynomials of a subrepresentation of a permutation representation

Map each basis element to a monomial recording its orbit. For invariant
vectors, the coordinates are constant on each orbit, so the coefficient
of that monomial determines every coordinate on the orbit. Averaging a
vector does not change its polynomial. Thus the dimension of the image
of any stable subspace is the dimension of its invariant vectors.

For triples of tabloids, the exponents will count triples of row numbers.
Concatenating the underlying words adds these exponents. This realizes a
product of Specht invariants in one polynomial ring.
-/

noncomputable section
namespace HookLean.Semigroup
open Module MvPolynomial

abbrev Color := ℕ × ℕ × ℕ
abbrev Poly := MvPolynomial Color ℚ
abbrev Exponent := Color →₀ ℕ

section Orbit
variable {G U V X : Type} [Group G] [AddCommGroup U] [Module ℚ U]
  [AddCommGroup V] [Module ℚ V]
  (ρ : Representation ℚ G U) (e : U →ₗ[ℚ] V) (b : Basis X ℚ V) (d : X → Exponent)

/-- Linear extension of the monomial assigned to each basis element. -/
def record : V →ₗ[ℚ] Poly :=
  b.constr ℚ fun x => monomial (d x) 1

theorem record_basis (x : X) : record b d (b x) = monomial (d x) 1 :=
  b.constr_basis _ _ _

/-- An embedding into a permutation module with a complete invariant `d`
for the basis orbits. -/
structure OrbitModel where
  injective : Function.Injective e
  act : G → V →ₗ[ℚ] V
  perm : G → X → X
  pinj : ∀ g, Function.Injective (perm g)
  basis : ∀ g x, act g (b x) = b (perm g x)
  intertwine : ∀ g u, e (ρ g u) = act g (e u)
  constant : ∀ g x, d (perm g x) = d x
  complete : ∀ x y, d x = d y → ∃ g, perm g x = y

variable {ρ e b d} (M : OrbitModel ρ e b d)
include M

private theorem OrbitModel.equivariant (g : G) (u : U) :
    record b d (e (ρ g u)) = record b d (e u) := by
  have he : (record b d).comp (M.act g) = record b d := by
    apply b.ext
    intro x
    rw [LinearMap.comp_apply, M.basis, record_basis, record_basis, M.constant]
  rw [M.intertwine]
  exact LinearMap.congr_fun he (e u)

private theorem OrbitModel.coord (g : G) (x : X) (u : ρ.invariants) :
    b.repr (e u.val) (M.perm g x) = b.repr (e u.val) x := by
  classical
  have he : (b.coord (M.perm g x)).comp (M.act g) = b.coord x := by
    apply b.ext
    intro y
    simp only [LinearMap.comp_apply, M.basis, Basis.coord_apply, Basis.repr_self,
      Finsupp.single_apply, (M.pinj g).eq_iff]
  have h := LinearMap.congr_fun he (e u.val)
  rw [LinearMap.comp_apply, ← M.intertwine, u.property g] at h
  exact h

variable [Fintype X]

private theorem OrbitModel.coeff (x : X) (u : ρ.invariants) :
    (record b d (e u.val)).coeff (d x) =
      ((Finset.univ.filter fun y => d y = d x).card : ℚ) * b.repr (e u.val) x := by
  classical
  conv_lhs => rw [← b.sum_repr (e u.val)]
  simp only [map_sum, map_smul, record_basis, smul_monomial, smul_eq_mul, mul_one,
    MvPolynomial.coeff_sum, coeff_monomial]
  rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun y hy => ?_
  obtain ⟨g, rfl⟩ := M.complete x y (Finset.mem_filter.mp hy).2.symm
  exact M.coord g x u

private theorem OrbitModel.inj :
    Function.Injective (((record b d).comp e).domRestrict ρ.invariants) := by
  intro u v h
  apply Subtype.ext
  apply M.injective
  apply b.ext_elem
  intro x
  change record b d (e u.val) = record b d (e v.val) at h
  have he := congrArg (fun p : Poly => p.coeff (d x)) h
  rw [M.coeff, M.coeff] at he
  have hp : 0 < (Finset.univ.filter fun y => d y = d x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne') he

variable [Fintype G]

omit [Fintype X] in
private theorem OrbitModel.range :
    LinearMap.range (((record b d).comp e).domRestrict ρ.invariants) =
      LinearMap.range ((record b d).comp e) := by
  let _ := invertibleOfNonzero (Nat.cast_ne_zero (R := ℚ) |>.mpr
    (Fintype.card_pos (α := G)).ne')
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩
  · rintro _ ⟨u,rfl⟩
    refine ⟨⟨ρ.averageMap u, ρ.averageMap_invariant u⟩, ?_⟩
    change record b d (e (ρ.averageMap u)) = record b d (e u)
    simp [Representation.averageMap, GroupAlgebra.average, map_sum, M.equivariant,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℚ _ (record b d (e u)), smul_smul]

theorem OrbitModel.finrank :
    Module.finrank ℚ (LinearMap.range ((record b d).comp e)) =
      Module.finrank ℚ ρ.invariants := by
  rw [← M.range, LinearMap.finrank_range_of_inj M.inj]

end Orbit

/-- Multiplication by a nonzero polynomial in a second image is injective.
This is the dimension inequality used for the semigroup property. -/
theorem finrank_le_of_products {A B C : Submodule ℚ Poly}
    [Module.Finite ℚ B] [Module.Finite ℚ C] (hB : 0 < finrank ℚ B)
    (h : ∀ x ∈ A, ∀ y ∈ B, x*y ∈ C) : finrank ℚ A ≤ finrank ℚ C := by
  obtain ⟨y, hy, hne⟩ := B.ne_bot_iff.mp (mt Submodule.finrank_eq_zero.mpr hB.ne')
  let f : A →ₗ[ℚ] C := ((LinearMap.mulRight ℚ y).comp A.subtype).codRestrict C
    (fun x => h x.val x.property y hy)
  have hf : Function.Injective f := by
    intro x x' hx
    exact Subtype.ext (mul_right_cancel₀ hne (congrArg Subtype.val hx))
  exact LinearMap.finrank_le_finrank_of_injective hf

end HookLean.Semigroup
