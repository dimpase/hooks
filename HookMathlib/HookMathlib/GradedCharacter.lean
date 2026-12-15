import TauCeti.LinearAlgebra.SymmetricPower.Basis
import TauCeti.RepresentationTheory.SymmetricPower
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.RepresentationTheory.ExteriorPower
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import Mathlib.RepresentationTheory.Character
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Basic.Complex.Basic
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# The graded character of symmetric and exterior powers

In each total degree take the direct sum of the tensor products over
all splittings of that degree. For a group element diagonal in the two
chosen bases, its trace series is a product of one factor per basis vector.
-/

noncomputable section
namespace HookLean.Graded
open PowerSeries Representation

variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (τ : Representation ℂ G W)

/-- Degree `n` of Sym(V) ⊗ Λ(W), with the diagonal action of the group. -/
def piece (n : ℕ) :=
  Representation.directSum fun s : ↥(Finset.antidiagonal n) =>
    (ρ.symmetricPower s.val.1).tprod (τ.exteriorPower s.val.2)

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

abbrev Space (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (n : ℕ) := DirectSum ↥(Finset.antidiagonal n) fun i =>
  TensorProduct ℂ (SymmetricPower ℂ (Fin i.val.1) V) ↥(⋀[ℂ]^i.val.2 W)

def series (g : G) : PowerSeries ℂ := mk fun n =>
  Representation.character (V := Space V W n) (piece ρ τ n) g

theorem series_eq (g : G) :
    series ρ τ g =
      mk (fun n => (ρ.symmetricPower n).character g) *
      mk (fun n => (τ.exteriorPower n).character g) := by
  ext n
  rw [series, coeff_mk, coeff_mul, piece, char_directSum]
  conv_rhs => rw [← Finset.sum_coe_sort]
  simp only [char_tensor, Pi.mul_apply, coeff_mk]

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {g : G}

omit [FiniteDimensional ℂ V] in
theorem symmetric_series (b : Module.Basis I ℂ V) (a : I → ℂ)
    (h : ∀ i, ρ g (b i) = a i • b i) :
    mk (fun n => (ρ.symmetricPower n).character g) =
      ∏ i, mk (fun n => a i ^ n) := by
  rw [← TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := ℂ)]
  ext n
  rw [coeff_mk, coeff_mk, character, symmetricPower_apply,
    b.trace_map_symmetricPower_of_apply (ρ g) a n h, ← TauCeti.eval_hsymm]
  simp

omit [FiniteDimensional ℂ W] in
theorem exterior_series (c : Module.Basis J ℂ W) (d : J → ℂ)
    (h : ∀ i, τ g (c i) = d i • c i) :
    mk (fun n => (τ.exteriorPower n).character g) =
      ∏ i, (1 + C (d i) * X) := by
  rw [← TauCeti.mk_multiset_esymm_eq_prod_one_add_X]
  ext n
  rw [coeff_mk, coeff_mk, character, exteriorPower_apply,
    c.trace_map_exteriorPower_of_apply (τ g) d n h, Finset.esymm_map_val]
  exact (Finset.sum_subtype _ (fun _ => Finset.mem_powersetCard_univ)
    (fun s => ∏ i ∈ s, d i)).symm

/-- The unrestricted and binary factors of the graded character. -/
theorem diagonal_series (b : Module.Basis I ℂ V) (c : Module.Basis J ℂ W)
    (a : I → ℂ) (d : J → ℂ)
    (hb : ∀ i, ρ g (b i) = a i • b i) (hc : ∀ i, τ g (c i) = d i • c i) :
    series ρ τ g =
      (∏ i, mk (fun n => a i ^ n)) * ∏ i, (1 + C (d i) * X) := by
  rw [series_eq, symmetric_series ρ b a hb, exterior_series τ c d hc]

end HookLean.Graded
