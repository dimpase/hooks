import HookMathlib.RowDPOrder

/-!
# Magnitudes in the row DP

A single coefficient of one matrix has magnitude at most `2^(4*d*e)`.
The bounds for partial states, final column sums and partial permutation
sums follow by counting matrices, independently of cancellation.
-/

namespace HookLean.RowDP

open Hooks Polynomial
open scoped Classical
variable {d e n : ℕ}

/-- The bound for one permutation pair. -/
def pairBound (d e n : ℕ) : ℕ := (n+1)^(4*d*e) * 2^(4*d*e)

/-- The bound on every coefficient, including the final signed sum. -/
def bound (d e n : ℕ) : ℕ := d.factorial * e.factorial * pairBound d e n

theorem pairBound_pos (d e n : ℕ) : 0 < pairBound d e n := by
  unfold pairBound
  positivity

theorem pairBound_le (d e n : ℕ) : pairBound d e n ≤ bound d e n :=
  Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))

theorem abs_sum {ι : Type*} {s : Finset ι} {f : ι → ℤ} {B : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ B) : (∑ i ∈ s, f i).natAbs ≤ s.card * B := by
  refine (Int.natAbs_sum_le s f).trans ?_
  simpa only [smul_eq_mul] using Finset.sum_le_card_nsmul s (fun i => (f i).natAbs) B h

theorem boundedTable_card (d e n : ℕ) :
    Fintype.card (BoundedTable d e n) = (n+1)^(4*d*e) := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring_nf

theorem permPair_card (d e : ℕ) : Fintype.card (PermPair d e) = d.factorial * e.factorial := by
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

theorem weight_bound (M : BoundedTable d e n) (a : ℕ) :
    ((weight M).coeff a).natAbs ≤ 2^(4*d*e) := by
  have hsign (p : Cell d e) : (cellSign p (entries M p)).natAbs = 1 := by
    by_cases hp : opposite p <;> simp [cellSign, hp, Int.natAbs_pow]
  rw [weight_eq, coeff_C_mul, Int.natAbs_mul, Int.natAbs_prod, product_eq,
    coeff_X_pow_mul', coeff_one_add_X_pow]
  simp only [hsign, Finset.prod_const_one, one_mul]
  split
  · rw [Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (h_le _))
  · exact Nat.zero_le _

private theorem sum_weight_bound (P : BoundedTable d e n → Prop) [DecidablePred P] (a : ℕ) :
    ((∑ M, if P M then weight M else 0 : ℤ[X]).coeff a).natAbs ≤ pairBound d e n := by
  rw [finsetSum_coeff, pairBound, ← boundedTable_card d e n, ← Finset.card_univ]
  apply abs_sum
  intro M _
  split
  · exact weight_bound M a
  · simp

def Small (B : ℕ) (U : State e) : Prop := ∀ c a, ((U c).coeff a).natAbs ≤ B

theorem snapshot_bound (ps : List (Cell d e)) (P : BoundedTable d e n → Prop) :
    Small (pairBound d e n) (snapshot ps P) := by
  intro c a
  unfold snapshot
  exact sum_weight_bound _ _

theorem schedule_bound (n : ℕ) (u : Coordinates d) (σ : Perm d) :
    Small (pairBound d e n) (run n (schedule e u σ) start) := by
  intro c a
  rw [run_start _ _ (schedule_nodup e u σ) (schedule_all u σ)]
  exact sum_weight_bound _ _

theorem finish_bound (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (cs : Finset (Bounded e n)) (a : ℕ) :
    ((finish u v π cs).coeff a).natAbs ≤ pairBound d e n := by
  rw [finish_eq]
  exact sum_weight_bound _ _

/-- Accumulated polynomial for a subset of the permutation pairs. -/
noncomputable def partialSum (n : ℕ) (u : Coordinates d) (v : Coordinates e)
    (s : Finset (PermPair d e)) : ℤ[X] :=
  ∑ π ∈ s, C (orientation u v π) * finish u v π (Finset.univ : Finset (Bounded e n))

theorem partialSum_bound (n : ℕ) (u : Coordinates d) (v : Coordinates e)
    (s : Finset (PermPair d e)) (a : ℕ) :
    ((partialSum n u v s).coeff a).natAbs ≤ s.card * pairBound d e n := by
  rw [partialSum, finsetSum_coeff]
  apply abs_sum
  intro π _
  rw [coeff_C_mul, Int.natAbs_mul, orientation_abs, one_mul]
  exact finish_bound _ _ _ _ a

theorem polynomial_bound (n : ℕ) (u : Coordinates d) (v : Coordinates e) (a : ℕ) :
    ((polynomial n u v).coeff a).natAbs ≤ bound d e n := by
  rw [bound, ← permPair_card, ← Finset.card_univ]
  exact partialSum_bound _ _ _ _ _

end HookLean.RowDP
