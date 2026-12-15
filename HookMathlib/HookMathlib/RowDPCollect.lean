import HookMathlib.RowDPScan

/-!
# Final column tests and signed accumulation

Each surviving entry is added or subtracted according to the constant
sign of the permutation pair. An arbitrary subset of the columns still
counts each matrix at most once, which avoids an extra factor from the
number of vectors when bounding the intermediate sums.
-/

namespace HookLean.RowDP

open Hooks Polynomial Work
variable {d e n r : ℕ}

abbrev Degrees (n : ℕ) := Fin (n+1) → ℤ

def negative (u : Coordinates d) (v : Coordinates e) (π : PermPair d e) : Bool :=
  decide (orientation u v π = -1)

private theorem add_orientation (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (x y : ℤ) : (if negative u v π then x-y else x+y) = x + orientation u v π * y := by
  have hs := Int.natAbs_eq (orientation u v π)
  rw [orientation_abs] at hs
  rcases hs with h | h <;> simp [negative, h, sub_eq_add_neg]

/-- Sum the retained column vectors at a fixed degree into accumulator `z`. -/
def collect (v : Coordinates e) (τ : Perm e) (neg : Bool) (U : Store e n)
    (a : Fin (n+1)) (z : ℤ) : List (Bounded e n) → Work ℤ
  | [] => ret z
  | c :: cs =>
    let tail := collect v τ neg U a z cs
    if columnOK v τ c then tail.seq fun x => arith neg x (U (c,a)) else tail

private theorem collect_bound (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (cs : Finset (Bounded e n)) (a : ℕ) (z : ℤ) (hz : z.natAbs ≤ r * pairBound d e n) :
    (z + orientation u v π * (finish u v π cs).coeff a).natAbs ≤ (r+1) * pairBound d e n := by
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, orientation_abs, one_mul, Nat.succ_mul]
  exact Nat.add_le_add hz (finish_bound _ _ _ _ _)

theorem collect_verified (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (cs : List (Bounded e n)) (hn : cs.Nodup) (a : Fin (n+1)) (z : ℤ)
    (hz : z.natAbs ≤ r * pairBound d e n) :
    (collect v π.2 (negative u v π) (project n (run n (schedule e u π.1) start)) a z cs).Verified
      (z + orientation u v π * (finish u v π cs.toFinset).coeff a.val)
      cs.length ((r+1) * pairBound d e n) := by
  induction cs with
  | nil =>
    simp only [collect, List.toFinset_nil, finish, Finset.sum_empty, coeff_zero, mul_zero, add_zero]
    exact ret_verified _ _ _
  | cons c cs ih =>
    obtain ⟨hc,hn⟩ := List.nodup_cons.mp hn
    have hfinish : finish u v π (c :: cs).toFinset =
        (if columnOK v π.2 c then run n (schedule e u π.1) start (values c) else 0) +
          finish u v π cs.toFinset := by
      rw [finish, List.toFinset_cons, Finset.sum_insert (by simpa using hc)]
      rfl
    rw [collect, List.length_cons]
    by_cases ho : columnOK v π.2 c
    · simp only [ho, ↓reduceIte]
      apply (ih hn).seq
      apply arith_verified
      · rw [add_orientation, hfinish, ite_eq_left ho, coeff_add, mul_add, project]
        ac_rfl
      · exact collect_bound _ _ _ _ _ _ hz
      · exact (project_bound (schedule_bound n u π.1) (c,a)).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
      · exact collect_bound _ _ _ _ _ _ hz
    · simp only [hfinish, ho, ↓reduceIte, zero_add]
      exact (ih hn).relax (Nat.le_succ _) le_rfl

/-- Evaluate one arithmetic computation per index, retaining the results. -/
def tabulate {ι : Type*} [DecidableEq ι] (f : ι → Work ℤ) : List ι → Work (ι → ℤ)
  | [] => ret 0
  | i :: is => (f i).seq fun x => (tabulate f is).map fun t => Function.update t i x

private theorem tabulate_verified {ι : Type*} [DecidableEq ι] {C B : ℕ}
    (f : ι → Work ℤ) (g : ι → ℤ) (hf : ∀ i, (f i).Verified (g i) C B) (is : List ι) :
    (tabulate f is).Verified (fun i => if i ∈ is then g i else 0) (is.length * C) B := by
  induction is with
  | nil =>
    simp only [tabulate, List.not_mem_nil, ↓reduceIte]
    exact ret_verified _ _ _
  | cons i is ih =>
    have h : (fun j => if j ∈ i :: is then g j else 0) =
        Function.update (fun j => if j ∈ is then g j else 0) i (g i) := by
      funext j
      by_cases he : j = i <;> simp [he]
    rw [tabulate, h, List.length_cons, Nat.succ_mul, Nat.add_comm]
    apply (hf i).seq
    exact ih.map _

/-- Incorporate the contribution of one pair into the coefficient vector. -/
def addPair (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (U : Store e n) (Z : Degrees n) : Work (Degrees n) :=
  tabulate (fun a => collect v π.2 (negative u v π) U a (Z a) (grid n (2*e)))
    (List.finRange (n+1))

theorem addPair_verified (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (Z : Degrees n) (hZ : ∀ a, (Z a).natAbs ≤ r * pairBound d e n) :
    (addPair u v π (project n (run n (schedule e u π.1) start)) Z).Verified
      (fun a => Z a + orientation u v π *
        (finish u v π (Finset.univ : Finset (Bounded e n))).coeff a.val)
      ((n+1)^(2*e+1)) ((r+1) * pairBound d e n) := by
  have h := tabulate_verified _ _
    (fun a => collect_verified u v π (grid n (2*e)) (grid_nodup _ _) a (Z a) (hZ a))
    (List.finRange (n+1))
  simpa only [addPair, grid_univ, List.mem_finRange, ↓reduceIte, List.length_finRange,
    grid_length, pow_succ' (n+1) (2*e)] using h

end HookLean.RowDP
