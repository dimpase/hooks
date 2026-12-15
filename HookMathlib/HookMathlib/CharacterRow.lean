import HookMathlib.Multiplicity
import HookMathlib.Power
import HookMathlib.Integral
import HookMathlib.Orthogonality
import HookLean.SampleBound

/-!
# From a representation to its integer row

This file constructs the mathematical row, using a representative of each
cycle type. The executable algorithm in HookLean.Sweep receives samples and
has no dependency on this choice. The normalization results require an
irreducible representation over an algebraically closed field.
-/

noncomputable section
namespace HookLean.Symmetric
open Representation

variable {n : ℕ} {K U V W : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

theorem symmetric_integer (ρ : Representation K (Sn n) U) (g : Sn n) :
    ∃ z : ℤ, (z : K) = ρ.character g :=
  char_integer ρ isConj_generator g

/-- Off the top layer the row is zero by convention. -/
def characterRow (ρ : Representation K (Sn n) U) (a : Point) : ℤ :=
  if h : a ∈ Grid.layer n n then
    (symmetric_integer ρ (idx_surjective h).choose).choose
  else 0

theorem isRow (ρ : Representation K (Sn n) U) : IsRow ρ (characterRow ρ) := by
  intro g
  rw [characterRow, dite_eq_left (idx_mem g), (symmetric_integer ρ _).choose_spec]
  have hc := (idx_eq_iff _ _).mp (idx_surjective (idx_mem g)).choose_spec
  obtain ⟨u, e⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hc)
  exact (ρ.char_conj _ u).symm.trans (congrArg ρ.character e)

theorem row_unique {ρ : Representation K (Sn n) U} {X : Values}
    (hX : IsRow ρ X) {a : Point} (ha : a ∈ Grid.layer n n) :
    X a = characterRow ρ a := by
  obtain ⟨g, rfl⟩ := idx_surjective ha
  exact Int.cast_injective (α := K) ((hX g).trans (isRow ρ g).symm)

/-- The classical character formula, with no assumptions on the three rows.
The three inputs are representations of S_n in characteristic zero. -/
theorem class_formula (ρ : Representation K (Sn n) U) (σ : Representation K (Sn n) V)
    (τ : Representation K (Sn n) W) :
    ClassBound.coefficient n (Grid.layer n n) (ClassBound.classSize n)
      (characterRow ρ) (characterRow σ) (characterRow τ) =
        (multiplicity ρ σ τ : ℤ) :=
  coefficient_multiplicity (isRow ρ) (isRow σ) (isRow τ)

section Irreducible
variable [IsAlgClosed K]

theorem norm_one (ρ : Representation K (Sn n) U) [ρ.IsIrreducible] :
    normalized n (characterRow ρ) := by
  classical
  have hn : (Nat.card (Sn n) : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let := invertibleOfNonzero hn
  have h := Representation.char_orthonormal ρ ρ
  have e : Nonempty (ρ.Equiv ρ) := ⟨Representation.Equiv.refl ρ⟩
  rw [ite_eq_left e] at h
  have hc := congrArg (fun t : K => (Nat.card (Sn n) : K) * t) h
  rw [mul_inv_cancel_left₀ hn, mul_one, group_card] at hc
  unfold normalized
  apply Int.cast_injective (α := K)
  rw [Int.cast_sum, Int.cast_natCast]
  refine Eq.trans ?_ hc
  apply Finset.sum_congr rfl
  intro g _
  rw [Int.cast_pow, sq, ← isRow ρ g⁻¹, idx_inv, isRow ρ g]

theorem char_square_le_z (ρ : Representation K (Sn n) U) [ρ.IsIrreducible]
    {a : Point} (ha : a ∈ Grid.layer n n) :
    (characterRow ρ a).natAbs ^ 2 ≤ ClassBound.z a :=
  centralizer_square_bound (norm_one ρ) a ha

/-- Magnitude bits in any partial sum, including the full numerator. -/
theorem class_sum_bits (ρ : Representation K (Sn n) U) (σ : Representation K (Sn n) V)
    (τ : Representation K (Sn n) W)
    [ρ.IsIrreducible] [σ.IsIrreducible] [τ.IsIrreducible] (hn : 0 < n) (j : ℕ) :
    ClassBound.bits (ClassBound.numerator ((Grid.layer n n).take j)
      (ClassBound.classSize n) (characterRow ρ) (characterRow σ) (characterRow τ)).natAbs ≤
      4 * n * ClassBound.bits n :=
  bits_of_orthogonality j hn (norm_one ρ) (norm_one σ) (norm_one τ)

/-- Explicit bit bound at *every* pass of the interpolation algorithm. -/
theorem interpolation_bits (ρ : Representation K (Sn n) U) [ρ.IsIrreducible]
    {F : Values} (h : SamplesFor n F (characterRow ρ))
    (i r : Nat) {x : Point} (hx : x ∈ Grid.points n) :
    ClassBound.bits (read (sweep (Grid.points n) F i r) x).natAbs ≤
      n + 4*n*ClassBound.bits n + 1 :=
  SampleBound.sweep_bits h (row_bound (norm_one ρ)) i r hx

end Irreducible
end HookLean.Symmetric
