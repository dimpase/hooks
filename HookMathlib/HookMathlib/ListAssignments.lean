import HookMathlib.ListFormula

/-!
# From listed arrays to binary assignments with all signs

Regroup the three lists by their three permutations. For each such
triple the paired equations determine the slacks. Passing to words
gives one global bijection including the permutations. Its sign identity
accounts for all three determinant signs and the constant leg phase.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv Arrays
open scoped Classical

variable {n j : ℕ} {μ ν ξ : Nat.Partition n}

abbrev LegPerm (μ : Nat.Partition n) := Perm (Fin (rank μ))

abbrev ByPermutation (μ ν ξ : Nat.Partition n) :=
  Σ σ : LegPerm μ, Σ τ : LegPerm ν, Σ π : LegPerm ξ,
    Records (permuted μ σ) (permuted ν τ) (permuted ξ π) n

local instance hitFinite (a b c : Axis) (L : ℕ) : Fintype (HitWords a b c L) :=
  @Subtype.fintype _ _ (Classical.decPred _) inferInstance

abbrev Assignments (μ ν ξ : Nat.Partition n) (L : ℕ) :=
  Σ σ : LegPerm μ, Σ τ : LegPerm ν, Σ π : LegPerm ξ,
    HitWords (permuted μ σ) (permuted ν τ) (permuted ξ π) L

instance assignmentsFinite (μ ν ξ : Nat.Partition n) (L : ℕ) : Fintype (Assignments μ ν ξ L) := by
  unfold Assignments
  infer_instance

/-- Move the three determinant permutations to the front without
altering the entries or the margin choices. -/
def regroup (μ ν ξ : Nat.Partition n) : ListedArrays μ ν ξ ≃ ByPermutation μ ν ξ where
  toFun
    | ⟨⟨σ,i⟩, ⟨τ,k⟩, ⟨π,l⟩, ⟨x,h⟩⟩ => ⟨σ,τ,π,⟨(i,k,l,x),h⟩⟩
  invFun
    | ⟨σ,τ,π,⟨(i,k,l,x),h⟩⟩ => ⟨⟨σ,i⟩, ⟨τ,k⟩, ⟨π,l⟩, ⟨x,h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every listed admissible array has exactly one active-bit assignment
with its determinant permutations, and every such hit arises this way. -/
def listAssignment (μ ν ξ : Nat.Partition n) (hbits : n < 2^(j+1)) :
    ListedArrays μ ν ξ ≃ Assignments μ ν ξ (j+1) :=
  (regroup μ ν ξ).trans <| sigmaCongrRight fun σ => sigmaCongrRight fun τ =>
    sigmaCongrRight fun π =>
      assignmentEquiv (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π) hbits

def legSum (μ : Nat.Partition n) := ∑ i, (coordinates μ).leg i

theorem permuted_legs (μ : Nat.Partition n) (σ : LegPerm μ) :
    ((permuted μ σ).map Prod.snd).sum = legSum μ := by
  rw [permuted, List.map_ofFn, List.sum_ofFn]
  exact Equiv.sum_comp σ (coordinates μ).leg

theorem permuted_phase (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    phase (permuted μ σ) (permuted ν τ) (permuted ξ π) =
      (-1 : ℤ)^(legSum μ + legSum ν + legSum ξ) := by
  simp only [phase, List.map_append, List.sum_append, permuted_legs]

def prefactor (μ ν ξ : Nat.Partition n) (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) : ℤ :=
  (Perm.sign σ : ℤ) * (Perm.sign τ : ℤ) * (Perm.sign π : ℤ) *
    (-1 : ℤ)^(legSum μ + legSum ν + legSum ξ)

def hitWeight {a b c : Axis} {L : ℕ} (x : HitWords a b c L) : ℤ :=
  Binary.weight column (Binary.pack column L x.val)

def assignmentSign {L : ℕ} (x : Assignments μ ν ξ L) : ℤ :=
  prefactor μ ν ξ x.1 x.2.1 x.2.2.1 * hitWeight x.2.2.2

/-- Part C. Pointwise preservation of the full sign, before summing. -/
theorem listAssignment_weight (hbits : n < 2^(j+1)) (x : ListedArrays μ ν ξ) :
    listWeight x = assignmentSign (listAssignment μ ν ξ hbits x) := by
  rcases x with ⟨⟨σ,i⟩, ⟨τ,k⟩, ⟨π,l⟩, ⟨x,h⟩⟩
  let y : Records (permuted μ σ) (permuted ν τ) (permuted ξ π) n := ⟨(i,k,l,x),h⟩
  have hw := assignment_weight (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π) hbits y
  rw [permuted_phase] at hw
  change _ = prefactor μ ν ξ σ τ π * hitWeight (assignmentEquiv
    (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π) hbits y)
  rw [prefactor, hitWeight, mul_assoc _ ((-1 : ℤ)^_), hw]
  simp only [listWeight, epsilon, signs, y]
  ac_rfl

/-- Global signed count on all binary hits. The bit bound is arbitrary
provided it can hold the size. -/
theorem kronecker_assignments (μ ν ξ : Nat.Partition n) (hbits : n < 2^(j+1)) :
    (kronecker μ ν ξ : ℤ) = ∑ x : Assignments μ ν ξ (j+1), assignmentSign x :=
  (sum_listWeight μ ν ξ).trans <|
    Fintype.sum_equiv (listAssignment μ ν ξ hbits) _ _ (listAssignment_weight hbits)


private theorem sum_fixed (hbits : n < 2^(j+1)) (σ : LegPerm μ) (τ : LegPerm ν)
    (π : LegPerm ξ) :
    (∑ y : Records (permuted μ σ) (permuted ν τ) (permuted ξ π) n, signs y.val) =
      phase (permuted μ σ) (permuted ν τ) (permuted ξ π) *
        ∑ w : HitWords (permuted μ σ) (permuted ν τ) (permuted ξ π) (j+1), hitWeight w := by
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (assignmentEquiv (permuted_size μ σ) (permuted_size ν τ)
    (permuted_size ξ π) hbits) _ _ fun y =>
      (assignment_weight (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π) hbits y).symm

/-- Lemma 3.2 with all three permutations fixed. The signs on the
left are the signs of the margin lists used in Proposition 3.1. -/
theorem signed_fixed_permutations (hbits : n < 2^(j+1))
    (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    (∑ i : Choice (permuted μ σ), ∑ k : Choice (permuted ν τ), ∑ l : Choice (permuted ξ π),
      epsilon (μ := μ) ⟨σ,i⟩ * epsilon (μ := ν) ⟨τ,k⟩ * epsilon (μ := ξ) ⟨π,l⟩ *
        (arrayNumber (μ := μ) (ν := ν) (ξ := ξ) ⟨σ,i⟩ ⟨τ,k⟩ ⟨π,l⟩ : ℤ)) =
      prefactor μ ν ξ σ τ π * ∑ w : HitWords (permuted μ σ) (permuted ν τ) (permuted ξ π) (j+1),
        hitWeight w := by
  rw [prefactor, mul_assoc _ ((-1 : ℤ)^_), ← permuted_phase σ τ π, ← sum_fixed hbits σ τ π, sum_records]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  simp only [arrayNumber, margins, epsilon]
  ac_rfl

/-- For the same three permutations, the digit recurrence computes
the signed hit sum including its constant leg phase. -/
theorem fixed_carry (hn : n ≠ 0) (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    contribution (permuted μ σ) (permuted ν τ) (permuted ξ π) n =
      (-1 : ℤ)^(legSum μ + legSum ν + legSum ξ) *
        ∑ w : HitWords (permuted μ σ) (permuted ν τ) (permuted ξ π) (n.log2+1), hitWeight w := by
  have hb := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  rw [contribution_eq _ _ _ n hn (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π),
    ← sum_records, ← permuted_phase σ τ π]
  exact sum_fixed hb σ τ π

/-- Direct expression for the recurrence indexed by three genuine
permutations. The constant leg phase is already in each contribution. -/
theorem kronecker_permutation_carry (μ ν ξ : Nat.Partition n) (hn : n ≠ 0) :
    (kronecker μ ν ξ : ℤ) =
      ∑ σ : LegPerm μ, ∑ τ : LegPerm ν, ∑ π : LegPerm ξ,
        (Perm.sign σ : ℤ) * (Perm.sign τ : ℤ) * (Perm.sign π : ℤ) *
          contribution (permuted μ σ) (permuted ν τ) (permuted ξ π) n := by
  have hb := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  rw [kronecker_assignments μ ν ξ hb, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [fixed_carry hn, ← mul_assoc, Finset.mul_sum]
  rfl

end HookLean.Young
