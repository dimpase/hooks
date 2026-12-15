import HookMathlib.RowDPCollect

/-!
# All permutation pairs

The executable computation uses the scalar scan once per pair, shared
across all final degrees. The arithmetic budget accounts for the scans
and for restoring the signed sum.
-/

namespace HookLean.RowDP

open Polynomial Work
variable {d e n : ℕ}

def pairBudget (d e n : ℕ) : ℕ :=
  4*d*e * cellBudget e n + (n+1)^(2*e+1)

theorem pairBudget_eq (d e n : ℕ) : pairBudget d e n = (8*d*e+1) * (n+1)^(2*e+1) := by
  rw [pairBudget, cellBudget]
  ring

/-- Process the tail first so that its table can be discarded before
computing the scan for the next pair. -/
def assemble (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e) :
    List (PermPair d e) → Work (Degrees n)
  | [] => ret 0
  | π :: ps => (assemble n u v ps).seq fun Z =>
    (rowRun e n u π.1).seq fun U => addPair u v π U Z

private theorem partialSum_cons (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e)
    (π : PermPair d e) (ps : List (PermPair d e)) (hπ : π ∉ ps) (a : ℕ) :
    (partialSum n u v (π :: ps).toFinset).coeff a =
      (partialSum n u v ps.toFinset).coeff a + orientation u v π *
        (finish u v π (Finset.univ : Finset (Bounded e n))).coeff a := by
  rw [partialSum, List.toFinset_cons, Finset.sum_insert (by simpa using hπ), coeff_add,
    coeff_C_mul, add_comm]
  rfl

theorem assemble_verified (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e)
    (ps : List (PermPair d e)) (hn : ps.Nodup) :
    (assemble n u v ps).Verified (fun a => (partialSum n u v ps.toFinset).coeff a.val)
      (ps.length * pairBudget d e n) (2 * bound d e n) := by
  induction ps with
  | nil =>
    simp only [assemble, List.toFinset_nil, partialSum, Finset.sum_empty, coeff_zero]
    exact ret_verified _ _ _
  | cons π ps ih =>
    obtain ⟨hπ,hps⟩ := List.nodup_cons.mp hn
    have hb : (ps.toFinset.card + 1) * pairBound d e n ≤ 2 * bound d e n := by
      have hcard := Finset.card_le_univ (π :: ps).toFinset
      rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using hπ), permPair_card]
        at hcard
      exact (Nat.mul_le_mul_right _ hcard).trans (Nat.le_mul_of_pos_left _ (by decide))
    have hscan := (rowRun_verified e n u π.1).relax le_rfl
      (Nat.mul_le_mul_left 2 (pairBound_le d e n))
    have hsum := (addPair_verified u v π
      (fun a => (partialSum n u v ps.toFinset).coeff a.val)
      (fun a => partialSum_bound n u v ps.toFinset a.val)).relax le_rfl hb
    simp only [assemble, partialSum_cons n u v π ps hπ, List.length_cons, Nat.succ_mul ps.length]
    apply (ih hps).seq
    exact hscan.seq (f := fun U => addPair u v π U
      (fun a => (partialSum n u v ps.toFinset).coeff a.val)) hsum

/-- Coefficients up to and including degree `n`, before division by `1 + X`. -/
def numerator (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e) : Work (Degrees n) :=
  assemble n u v (permPairs d e)

theorem numerator_verified (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e) :
    (numerator n u v).Verified (fun a => (polynomial n u v).coeff a.val)
      (d.factorial * e.factorial * pairBudget d e n) (2 * bound d e n) := by
  have h := assemble_verified n u v (permPairs d e) (permPairs_nodup d e)
  rw [permPairs_length, permPairs_univ] at h
  exact h

end HookLean.RowDP
