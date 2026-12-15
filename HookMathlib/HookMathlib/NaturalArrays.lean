import HookMathlib.ListAssignments

/-!
# Proposition 3.1 for arrays of natural numbers

The orbit computation stores each entry in `Fin (n+1)`. Here the
definition of an array uses arbitrary natural numbers, with exactly
the three plane sums and the capacity constraints of the paper.
The total of the first set of margins bounds every entry. This
gives an equivalence, including at size zero, that changes no value.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv

section
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- One family of plane sums suffices to bound every entry. -/
theorem entry_le_total {r : I → ℕ} (x : I × J × K → ℕ)
    (hr : ∀ i, ∑ j, ∑ k, x (i,j,k) = r i) (p : I × J × K) :
    x p ≤ ∑ i, r i := by
  classical
  have h : ∑ q, x q = ∑ i, r i := by simp only [Fintype.sum_prod_type, hr]
  rw [← h]
  exact Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

end

variable {n j : ℕ} {μ ν ξ : Nat.Partition n}
  (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ)

abbrev Blocks (R : MarginList μ) := Block (permuted μ R.1)

/-- The nonnegative integer arrays counted by N(R,S,T). -/
def NaturalArray (R : MarginList μ) (S : MarginList ν) (T : MarginList ξ) :=
  {x : Blocks R × Blocks S × Blocks T → ℕ //
    (∀ i, ∑ j, ∑ k, x (i,j,k) = margins R i) ∧
    (∀ j, ∑ i, ∑ k, x (i,j,k) = margins S j) ∧
    (∀ k, ∑ i, ∑ j, x (i,j,k) = margins T k) ∧
    (∀ p, marked (p.1.2,p.2.1.2,p.2.2.2) = true → x p ≤ 1)}

theorem natural_entry (x : NaturalArray R S T) (p : Blocks R × Blocks S × Blocks T) :
    x.val p ≤ n :=
  (entry_le_total x.val x.property.1 p).trans_eq (margins_sum R)

/-- Only insert or forget the proof that the entry fits in the
finite range. In both directions the underlying numbers are unchanged. -/
def naturalEquiv : NaturalArray R S T ≃ ArrayFor R S T where
  toFun x := ⟨fun p => ⟨x.val p, Nat.lt_succ_of_le (natural_entry R S T x p)⟩,x.property⟩
  invFun x := ⟨fun p => (x.val p).val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance naturalFinite : Fintype (NaturalArray R S T) :=
  Fintype.ofEquiv _ (naturalEquiv R S T).symm

theorem arrayNumber_natural :
    arrayNumber R S T = Fintype.card (NaturalArray R S T) :=
  (arrayNumber_card R S T).trans (Fintype.card_congr (naturalEquiv R S T).symm)

/-- Proposition 3.1 with no auxiliary bound in the definition of N. -/
theorem signed_array_natural (μ ν ξ : Nat.Partition n) :
    (kronecker μ ν ξ : ℤ) =
      ∑ R : MarginList μ, ∑ S : MarginList ν, ∑ T : MarginList ξ,
        epsilon R * epsilon S * epsilon T * (Fintype.card (NaturalArray R S T) : ℤ) := by
  rw [signed_array_lists]
  simp only [arrayNumber_natural]

abbrev NaturalRecords (μ ν ξ : Nat.Partition n) :=
  Σ R : MarginList μ, Σ S : MarginList ν, Σ T : MarginList ξ, NaturalArray R S T

/-- Carry all three original lists along with the same numerical array. -/
def naturalRecordsEquiv (μ ν ξ : Nat.Partition n) : NaturalRecords μ ν ξ ≃ ListedArrays μ ν ξ :=
  sigmaCongrRight fun R => sigmaCongrRight fun S => sigmaCongrRight fun T => naturalEquiv R S T

def naturalAssignment (μ ν ξ : Nat.Partition n) (h : n < 2^(j+1)) :
    NaturalRecords μ ν ξ ≃ Assignments μ ν ξ (j+1) :=
  (naturalRecordsEquiv μ ν ξ).trans (listAssignment μ ν ξ h)

theorem naturalAssignment_weight (h : n < 2^(j+1)) (x : NaturalRecords μ ν ξ) :
    epsilon x.1 * epsilon x.2.1 * epsilon x.2.2.1 =
      assignmentSign (naturalAssignment μ ν ξ h x) :=
  listAssignment_weight h (naturalRecordsEquiv μ ν ξ x)

end HookLean.Young
