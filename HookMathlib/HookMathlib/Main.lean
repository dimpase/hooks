import HookMathlib.Frobenius
import HookMathlib.Partition
import HookLean.Work

/-!
# What the interpolation algorithm guarantees

All definitions in this file use the actual permutation group. The bounds
count samples and subtractions and bound operand lengths. They intentionally
do not charge for finding values of the sample oracle.
-/

noncomputable section
namespace HookLean.Symmetric

open ClassBound

variable {n : ℕ} {K U V W : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- One character row. The premise is equality with the integer group sum
on the grid, not access to a supplied row or a prescribed answer. -/
theorem one_row (ρ : Representation K (Sn n) U) {F : Values}
    (h : ∀ x ∈ Grid.points n, F x = frobenius ρ x) :
    IsRow ρ (row n F) ∧
    (Work.run (Grid.points n) F 0 n).calls ≤ (n+1) * Fintype.card (Nat.Partition n) ∧
    (Work.run (Grid.points n) F 0 n).subs ≤
      (n+1) * Fintype.card (Nat.Partition n) * (n*(n+1)/2) := by
  have hs : SamplesFor n F (characterRow ρ) :=
    fun x hx => (h x hx).trans (frobenius_samples ρ x hx)
  rw [← p_eq_card]
  refine ⟨?_, Work.calls_le n F, Work.subs_le n F⟩
  intro g
  rw [row_correct hs (idx_mem g), isRow ρ g]

/-- All three sweeps compute the tensor multiplicity. Only the values
on the finite grid are specified. At any prefix of the subsequent class
sum, the numerator has at most 4 n bits(n) magnitude bits. -/
theorem exact_and_bounded [IsAlgClosed K]
    (ρ : Representation K (Sn n) U) (σ : Representation K (Sn n) V)
    (τ : Representation K (Sn n) W) [ρ.IsIrreducible] [σ.IsIrreducible] [τ.IsIrreducible]
    (hn : 0 < n) {F G H : Values}
    (hF : ∀ x ∈ Grid.points n, F x = frobenius ρ x)
    (hG : ∀ x ∈ Grid.points n, G x = frobenius σ x)
    (hH : ∀ x ∈ Grid.points n, H x = frobenius τ x) :
    fromSamples n F G H = (multiplicity ρ σ τ : ℤ) ∧
    (∀ j : ℕ, bits (numerator ((Grid.layer n n).take j) (classSize n)
       (row n F) (row n G) (row n H)).natAbs ≤ 4*n*bits n) := by
  refine ⟨recover_multiplicity ρ σ τ hF hG hH, fun j => ?_⟩
  apply symmetric_prefix_bits j hn
  · intro a ha
    rw [row_unique (one_row ρ hF).1 ha]
    exact row_bound (norm_one ρ) a ha
  · intro a ha
    rw [row_unique (one_row σ hG).1 ha]
    exact row_bound (norm_one σ) a ha
  · intro a ha
    rw [row_unique (one_row τ hH).1 ha]
    exact row_bound (norm_one τ) a ha

/-- Cost of the calls and scalar differences only. Specify a bit cost P
per sample and S per subtraction. The bound is linear in p(n), with the
remaining factor polynomial in n whenever P and S are polynomial in n. -/
def interpolationCharge (n P S : ℕ) (F : Values) : ℕ :=
  let profile := Work.run (Grid.points n) F 0 n
  profile.calls * P + profile.subs * S

theorem interpolationCharge_le (n P S : ℕ) (F : Values) :
    interpolationCharge n P S F ≤
      Fintype.card (Nat.Partition n) * ((n+1)*(P + n*(n+1)/2*S)) := by
  have e := Nat.add_le_add (Nat.mul_le_mul_right P (Work.calls_le n F))
    (Nat.mul_le_mul_right S (Work.subs_le n F))
  rw [p_eq_card] at e
  apply e.trans
  rw [← Nat.mul_assoc _ (n+1) (P + _), Nat.mul_add _ P]
  exact le_of_eq (by congr 1 <;> ac_rfl)

end HookLean.Symmetric
