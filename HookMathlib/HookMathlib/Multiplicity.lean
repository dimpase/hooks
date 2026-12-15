import HookLean.Sweep
import HookMathlib.ClassSize
import Mathlib.RepresentationTheory.Character

/-!
# The class sum computes a dimension of intertwining maps

The group is the actual symmetric group on Fin n. The coefficient field
may be any field of characteristic zero. No irreducibility is needed
for the dimension identity.
-/

noncomputable section
namespace HookLean.Symmetric

open Representation Module
abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

variable {n : ℕ} {K U V W : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The character on an actual permutation, indexed by all cycle counts. -/
def IsRow (ρ : Representation K (Sn n) U) (X : Values) : Prop :=
  ∀ g, (X (idx g) : K) = ρ.character g

/-- The definition of the Kronecker coefficient when the inputs are Specht modules. -/
def multiplicity (ρ : Representation K (Sn n) U) (σ : Representation K (Sn n) V)
    (τ : Representation K (Sn n) W) : ℕ :=
  finrank K (IntertwiningMap τ (tprod ρ σ))

theorem group_card (n : ℕ) : Nat.card (Sn n) = fact n := by
  rw [Sn, Nat.card_perm, Nat.card_fin, fact_eq]

variable {ρ : Representation K (Sn n) U} {σ : Representation K (Sn n) V}
  {τ : Representation K (Sn n) W} {X Y Z F G H : Values}

/-- The class formula with a common integer denominator, derived from the
character of a tensor product and the trace of the averaging operator. -/
theorem class_identity (hX : IsRow ρ X) (hY : IsRow σ Y) (hZ : IsRow τ Z) :
    ClassBound.numerator (Grid.layer n n) (ClassBound.classSize n) X Y Z =
      (fact n : ℤ) * (multiplicity ρ σ τ : ℤ) := by
  have hn : (Nat.card (Sn n) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have h := card_inv_mul_sum_char_mul_char_eq_finrank τ (tprod ρ σ)
  have hc := congrArg (fun t : K => (Nat.card (Sn n) : K) * t) h
  rw [mul_inv_cancel_left₀ hn, char_tensor, group_card] at hc
  apply Int.cast_injective (α := K)
  rw [← group_sum, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
  refine Eq.trans ?_ hc
  apply Finset.sum_congr rfl
  intro g _
  rw [Int.cast_mul, Int.cast_mul, hX g, hY g, Pi.mul_apply, ← hZ g⁻¹, idx_inv]

/-- A reduction from the dimension problem to three finite tables of
specialized Frobenius samples. All divisions in the final formula are exact. -/
theorem interpolation_multiplicity (hX : IsRow ρ X) (hY : IsRow σ Y) (hZ : IsRow τ Z)
    (hF : SamplesFor n F X) (hG : SamplesFor n G Y) (hH : SamplesFor n H Z) :
    fromSamples n F G H = (multiplicity ρ σ τ : ℤ) :=
  fromSamples_correct hF hG hH (class_identity hX hY hZ)

/-- In particular an integer class sum computes the correct multiplicity
even if the chosen functions have different values off the cycle-type layer. -/
theorem coefficient_multiplicity (hX : IsRow ρ X) (hY : IsRow σ Y) (hZ : IsRow τ Z) :
    ClassBound.coefficient n (Grid.layer n n) (ClassBound.classSize n) X Y Z =
      (multiplicity ρ σ τ : ℤ) :=
  ClassBound.coefficient_eq (class_identity hX hY hZ)

end HookLean.Symmetric
