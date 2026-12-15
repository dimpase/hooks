import HookMathlib.MarginLists
import HookMathlib.RepresentationSums
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Invariants

/-!
# Invariant tensors in the proof of Proposition 3.1

For the symmetric group the source of an intertwiner can be moved to
the tensor product without leaving a dual. The resulting equivalence
of spaces applies both to Specht modules and to the induced summands.
Finally, the invariant dimension of an individual cell module is the
zero or one of the signed Burnside calculation.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti Representation Module
open scoped Classical

variable {n : ℕ}

section
variable {E U V W : Type*} [Field E] [CharZero E]
  [AddCommGroup U] [Module E U]
  [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] [FiniteDimensional E W]
  (ρ : Representation E (Perm (Fin n)) U)
  (σ : Representation E (Perm (Fin n)) V)
  (τ : Representation E (Perm (Fin n)) W)

/-- A permutation and its inverse have the same cycle type. -/
theorem symmetric_self_dual [FiniteDimensional E U] : Nonempty (ρ.Equiv ρ.dual) := by
  apply nonempty_equiv_of_character_eq
  funext g
  rw [char_dual]
  exact ClassFunction.eq_of_isConj (ClassFunction.ofCharacter ρ)
    (show IsConj g g⁻¹ from Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv g).symm)

/-- Choose a self-duality on the third representation. Then tensor it
with the identity and use the tensor-Hom equivalence on fixed vectors. -/
def tensorHomEquiv :
    ((ρ.tprod σ).tprod τ).invariants ≃ₗ[E] τ.IntertwiningMap (ρ.tprod σ) :=
  let e := (Representation.TensorProduct.comm (ρ.tprod σ) τ).trans
    (((symmetric_self_dual τ).some.tprod (Representation.Equiv.refl (ρ.tprod σ))).trans
      (Representation.Equiv.dualTensorHom τ (ρ.tprod σ)))
  e.invariantsLinearEquiv.trans (invariantsEquivIntertwiningMap τ (ρ.tprod σ))

theorem multiplicity_invariants :
    Symmetric.multiplicity ρ σ τ = finrank E ((ρ.tprod σ).tprod τ).invariants :=
  (tensorHomEquiv ρ σ τ).finrank_eq.symm

end

theorem kronecker_invariants (μ ν ξ : Nat.Partition n) :
    kronecker μ ν ξ = finrank ℂ (tprod (tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)
      (spechtModuleℂ ξ).ρ).invariants := multiplicity_invariants ..

theorem list_invariants {μ ν ξ : Nat.Partition n}
    (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :
    finrank ℂ (tprod (tprod (listModule R).ρ (listModule S).ρ) (listModule T).ρ).invariants =
      arrayNumber R S T := by
  rw [← multiplicity_invariants]
  exact signedYoung_multiplicity Prod.snd Prod.snd Prod.snd
    (coloringOfSum _ (margins_sum R)) (coloringOfSum _ (margins_sum S))
    (coloringOfSum _ (margins_sum T))

/-- For a common refinement of the three block partitions, each index
is a cell. The corresponding summand has one invariant dimension
exactly when all its marked cells have capacity at most one. -/
theorem signedYoung_invariants {I : Type} [Fintype I] [DecidableEq I]
    {r : I → ℕ} (s : I → Bool) (f : Coloring n r) :
    finrank ℂ (Representation.invariants (signedYoung ℂ s f).ρ) =
      if ∀ i, s i = true → r i ≤ 1 then 1 else 0 := by
  have hn : (Nat.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  apply Nat.cast_injective (R := ℂ)
  rw [← card_inv_mul_sum_char_eq_finrank]
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn, Nat.card_perm, Nat.card_fin]
  simp only [FDRep.character_ρ, signedYoung_character, ← Int.cast_sum,
    signed_burnside n s r (coloring_total f)]
  split <;> simp

/-- The summand indexed by one array in `signedYoung_triple_tensor`.
The first three conditions in `Admissible` are already its margins. -/
theorem cell_invariants {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    [DecidableEq I] [DecidableEq J] [DecidableEq K]
    {r : I → ℕ} {v : J → ℕ} {w : K → ℕ}
    (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (h : ∑ i, r i = n) (x : I × J × K → Fin (n+1)) (hx : HasMargins r v w x) :
    finrank ℂ (Representation.invariants (signedYoung ℂ (jointSign s t u)
      (coloringOfSum _ (total_of_margins r v w h x hx))).ρ) =
        if Admissible s t u r v w x then 1 else 0 := by
  rw [signedYoung_invariants]
  have he : Admissible s t u r v w x ↔ ∀ p, jointSign s t u p = true → (x p).val ≤ 1 :=
    ⟨fun h => h.2.2.2, fun h => ⟨hx.1,hx.2.1,hx.2.2,h⟩⟩
  simp only [he]

end HookLean.Young
