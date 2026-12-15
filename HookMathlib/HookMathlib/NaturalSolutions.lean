import HookMathlib.NaturalArrays

/-!
# Lemma 3.2 for the nonnegative integer solutions of the paired equations

Both cells and slacks range over the naturals. Finiteness follows from
the equations, even for axes of different sizes. For axes of equal size
we give the bijections to records with chosen margins and to hit words.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv

namespace Arrays

/-- The set Z of Section 3, with one slack for each pair of planes. -/
structure NaturalSolution (a b c : Axis) where
  x : Cell a.length b.length c.length → ℕ
  slack : Fin (a.length+b.length+c.length) → ℕ
  total : ∀ r, plane x r false + plane x r true =
    (coords a b c r).1 + (coords a b c r).2 + 1
  cap : ∀ r, plane x r true + slack r = (coords a b c r).2
  signCell : ∀ p, marked (p.1.2,p.2.1.2,p.2.2.2) = true → x p ≤ 1

variable {a b c : Axis} {n j : ℕ}

theorem NaturalSolution.slack_eq (z : NaturalSolution a b c) (r) :
    z.slack r = (coords a b c r).2 - plane z.x r true := by
  rw [← z.cap r, Nat.add_sub_cancel_left]

/-- There is no multiplicity from the nonnegative slacks. -/
theorem NaturalSolution.ext {z w : NaturalSolution a b c} (h : z.x = w.x) : z = w := by
  have hs : z.slack = w.slack := funext fun r => by rw [z.slack_eq, w.slack_eq, h]
  cases z
  cases w
  congr

theorem NaturalSolution.bound (z : NaturalSolution a b c) (p) :
    z.x p ≤ rhs a b c (totalRow (posA b.length c.length p.1.1)) := by
  rw [rhs_total, ← z.total]
  refine (entry_le_plane _ p).trans ?_
  cases p.1.2
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

instance naturalSolutionFinite : Fintype (NaturalSolution a b c) :=
  Fintype.ofInjective (fun z : NaturalSolution a b c =>
    fun p => (⟨z.x p, Nat.lt_succ_of_le (z.bound p)⟩ :
      Fin (rhs a b c (totalRow (posA b.length c.length p.1.1)) + 1)))
    fun _ _ h => NaturalSolution.ext (funext fun p => congrArg Fin.val (congrFun h p))

/-- Restoring the slacks is independent of any choice of binary width. -/
def complete (y : Records a b c n) : NaturalSolution a b c where
  x := entries y.val
  slack r := (coords a b c r).2 - plane (entries y.val) r true
  total r := (allowed_balanced y.property r).1
  cap r := Nat.add_sub_of_le (allowed_balanced y.property r).2
  signCell := ((allowed_iff _).mp y.property).2.2.2

variable (ha : size a = n) (hb : size b = n) (hc : size c = n)

/-- Each even plane sum recovers one margin choice. -/
def naturalRecords : Records a b c n ≃ NaturalSolution a b c where
  toFun := complete
  invFun z :=
    let h := (balanced_iff _).mp (show Balanced a b c z.x from
      fun r => ⟨z.total r, (Nat.le_add_right _ _).trans_eq (z.cap r)⟩)
    let y : Data a b c n := (recover h.1, recover h.2.1, recover h.2.2,
      fun p => ⟨z.x p, Nat.lt_succ_of_le ((z.bound p).trans (rhs_le a b c n ha hb hc _))⟩)
    ⟨y, (allowed_iff y).mpr ⟨recovered_margin h.1, recovered_margin h.2.1,
      recovered_margin h.2.2, z.signCell⟩⟩
  left_inv _ := record_ext rfl
  right_inv _ := NaturalSolution.ext rfl

variable (hbits : n < 2^(j+1))

def naturalWords : HitWords a b c (j+1) ≃ NaturalSolution a b c :=
  (assignmentEquiv ha hb hc hbits).symm.trans (naturalRecords ha hb hc)

theorem naturalWords_x (w : HitWords a b c (j+1)) :
    (naturalWords ha hb hc hbits w).x = entry (Binary.pack column (j+1) w.val) := rfl

theorem naturalWords_slack (w : HitWords a b c (j+1)) (r) :
    (naturalWords ha hb hc hbits w).slack r =
      slackValue (Binary.pack column (j+1) w.val) r :=
  (slack_unique w.property r).symm

/-- The exponent in the paper is a sum over sign cells only. -/
def signTotal (z : NaturalSolution a b c) : ℕ :=
  ∑ p with marked (p.1.2,p.2.1.2,p.2.2.2) = true, z.x p

theorem signTotal_eq (z : NaturalSolution a b c) :
    cellSign z.x = (-1 : ℤ) ^ signTotal z := by
  rw [cellSign, signTotal, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  cases marked (p.1.2,p.2.1.2,p.2.2.2) <;> simp

theorem naturalWords_weight (w : HitWords a b c (j+1)) :
    hitWeight w = (-1 : ℤ) ^ signTotal (naturalWords ha hb hc hbits w) := by
  rw [hitWeight, weight_eq, ← signTotal_eq, naturalWords_x ha hb hc hbits w]

/-- Pointwise sign identity stated entirely on records and natural solutions. -/
theorem naturalRecords_weight (y : Records a b c n) :
    phase a b c * (-1 : ℤ) ^ signTotal (naturalRecords ha hb hc y) = signs y.val := by
  rw [← signTotal_eq]
  change phase a b c * cellSign (entries y.val) = _
  rw [sign_eq, even_exponent]
  simp only [phase, List.map_append, List.sum_append, pow_add, signs, ← hook_sign]
  ac_rfl

end Arrays

open Arrays
open scoped Classical
attribute [local instance] hitFinite
variable {n j : ℕ} {μ ν ξ : Nat.Partition n}

/-- The choices of even entries and arrays for three specified permutations. -/
abbrev FixedArrays (μ ν ξ : Nat.Partition n) (σ : LegPerm μ) (τ : LegPerm ν)
    (π : LegPerm ξ) :=
  Σ i : Choice (permuted μ σ), Σ k : Choice (permuted ν τ), Σ l : Choice (permuted ξ π),
    NaturalArray (μ := μ) (ν := ν) (ξ := ξ) ⟨σ,i⟩ ⟨τ,k⟩ ⟨π,l⟩

section
variable (μ ν ξ : Nat.Partition n) (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ)

private def fixedRecords : FixedArrays μ ν ξ σ τ π ≃
    Records (permuted μ σ) (permuted ν τ) (permuted ξ π) n where
  toFun
    | ⟨i,k,l,x⟩ => ⟨(i,k,l,(naturalEquiv _ _ _ x).val),x.property⟩
  invFun
    | ⟨⟨i,k,l,x⟩,h⟩ => ⟨i,k,l,⟨fun p => (x p).val,h⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Fixed-permutation form of the bijection, with unbounded entries on both sides. -/
def fixedSolution : FixedArrays μ ν ξ σ τ π ≃
    NaturalSolution (permuted μ σ) (permuted ν τ) (permuted ξ π) :=
  (fixedRecords μ ν ξ σ τ π).trans
    (naturalRecords (permuted_size μ σ) (permuted_size ν τ) (permuted_size ξ π))

theorem fixedSolution_x (y : FixedArrays μ ν ξ σ τ π) :
    (fixedSolution μ ν ξ σ τ π y).x = y.2.2.2.val := rfl

theorem fixedSolution_weight (y : FixedArrays μ ν ξ σ τ π) :
    epsilon (μ := μ) ⟨σ,y.1⟩ * epsilon (μ := ν) ⟨τ,y.2.1⟩ * epsilon (μ := ξ) ⟨π,y.2.2.1⟩ =
      prefactor μ ν ξ σ τ π * (-1 : ℤ) ^ signTotal (fixedSolution μ ν ξ σ τ π y) := by
  rw [prefactor, mul_assoc _ ((-1 : ℤ)^_), ← permuted_phase σ τ π, fixedSolution,
    Equiv.trans_apply, naturalRecords_weight]
  rcases y with ⟨i,k,l,x⟩
  simp only [epsilon, signs, fixedRecords]
  ac_rfl

end

/-- The value of the inner sum is independent of the chosen bit width. -/
theorem hitSum_natural (hbits : n < 2^(j+1)) (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    (∑ w : HitWords (permuted μ σ) (permuted ν τ) (permuted ξ π) (j+1), hitWeight w) =
      ∑ z : NaturalSolution (permuted μ σ) (permuted ν τ) (permuted ξ π),
        (-1 : ℤ) ^ signTotal z :=
  Fintype.sum_equiv (naturalWords (permuted_size μ σ) (permuted_size ν τ)
    (permuted_size ξ π) hbits) _ _ (naturalWords_weight _ _ _ hbits)

/-- Lemma 3.2 with the two sides indexed directly by the objects of
Section 3. Neither the arrays nor the solutions have a width parameter. -/
theorem signed_paired_natural (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    (∑ i : Choice (permuted μ σ), ∑ k : Choice (permuted ν τ), ∑ l : Choice (permuted ξ π),
      epsilon (μ := μ) ⟨σ,i⟩ * epsilon (μ := ν) ⟨τ,k⟩ * epsilon (μ := ξ) ⟨π,l⟩ *
        (Fintype.card (NaturalArray (μ := μ) (ν := ν) (ξ := ξ) ⟨σ,i⟩ ⟨τ,k⟩ ⟨π,l⟩) : ℤ)) =
      prefactor μ ν ξ σ τ π *
        ∑ z : NaturalSolution (permuted μ σ) (permuted ν τ) (permuted ξ π),
          (-1 : ℤ) ^ signTotal z := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (fixedSolution μ ν ξ σ τ π)]
  simp only [← fixedSolution_weight]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

/-- The carry computation for a single triple of determinant permutations. -/
theorem fixed_carry_natural (hn : n ≠ 0) (σ : LegPerm μ) (τ : LegPerm ν) (π : LegPerm ξ) :
    contribution (permuted μ σ) (permuted ν τ) (permuted ξ π) n =
      (-1 : ℤ)^(legSum μ + legSum ν + legSum ξ) *
        ∑ z : NaturalSolution (permuted μ σ) (permuted ν τ) (permuted ξ π),
          (-1 : ℤ) ^ signTotal z := by
  rw [fixed_carry hn, hitSum_natural (show n < 2^(n.log2+1) from Nat.lt_log2_self) σ τ π]

/-- Sum over all permutations, including the empty diagrams. -/
theorem kronecker_paired_natural (μ ν ξ : Nat.Partition n) :
    (kronecker μ ν ξ : ℤ) =
      ∑ σ : LegPerm μ, ∑ τ : LegPerm ν, ∑ π : LegPerm ξ, prefactor μ ν ξ σ τ π *
        ∑ z : NaturalSolution (permuted μ σ) (permuted ν τ) (permuted ξ π),
          (-1 : ℤ) ^ signTotal z := by
  rw [signed_array_natural, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun σ _ => ?_
  conv_lhs =>
    enter [2,i]
    rw [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  conv_lhs =>
    enter [2,i,2,k]
    rw [Fintype.sum_sigma]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun π _ => signed_paired_natural σ τ π

end HookLean.Young
