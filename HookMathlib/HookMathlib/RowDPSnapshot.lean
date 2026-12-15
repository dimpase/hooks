import HookMathlib.RowDPWeights

/-!
# The partial-matrix invariant for a cell transition

A state records the running column sums and the exterior-power generating
polynomial. The proof represents every partial matrix by a full matrix
whose unvisited cells are zero. To advance one cell, swap its value with
the index of the convolution sum.
-/

noncomputable section
namespace HookLean.RowDP

open Hooks Polynomial
open scoped Classical

variable {d e n : ℕ}

abbrev State (e : ℕ) := Sums e → ℤ[X]

def start : State e := fun c => if c = 0 then 1 else 0

/-- Read off the coefficient at the given column sums after multiplying
by the generating polynomial of one cell. -/
def transition (n : ℕ) (p : Cell d e) (U : State e) : State e := fun c =>
  ∑ m : Fin (n+1), if m.val ≤ c p.2
    then signedFactor p m.val * U (c - Pi.single p.2 m.val) else 0

def ZeroOn (ps : List (Cell d e)) (M : BoundedTable d e n) : Prop :=
  ∀ p ∈ ps, M p = 0

/-- `ps` consists of unvisited cells. `P` records tests already made. -/
def snapshot (ps : List (Cell d e)) (P : BoundedTable d e n → Prop) : State e := fun c =>
  ∑ M, if ZeroOn ps M ∧ P M ∧ cols (entries M) = c then weight M else 0

theorem snapshot_all (ps : List (Cell d e)) (hall : ∀ p, p ∈ ps) :
    snapshot ps (fun _ : BoundedTable d e n => True) = start := by
  funext c
  rw [snapshot, Fintype.sum_eq_single 0]
  · have hcols : cols (entries (0 : BoundedTable d e n)) = 0 := by
      funext j
      simp [cols, entries]
    simp [ZeroOn, weight_zero, hcols, start, eq_comm]
  · intro M hM
    have hnot : ¬ZeroOn ps M := fun h => hM (funext fun p => h p (hall p))
    simp [hnot]

private theorem weight_restore (p : Cell d e) (M : BoundedTable d e n) :
    signedFactor p (M p).val * weight (Function.update M p 0) = weight M := by
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),
    ← Finset.mul_prod_erase Finset.univ (fun q => signedFactor q (entries M q))
      (Finset.mem_univ p)]
  simp only [entries, Function.update_self, Fin.val_zero, signedFactor_zero, one_mul]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]

private theorem cols_restore (p : Cell d e) (M : BoundedTable d e n) :
    cols (entries (Function.update M p 0)) + Pi.single p.2 (M p).val =
      cols (entries M) := by
  funext j
  simp only [Pi.add_apply, Pi.single_apply, cols, entries]
  rw [← Fintype.sum_ite_eq' p.1 (fun _ => if j = p.2 then (M p).val else 0),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = p.1 <;> by_cases hj : j = p.2 <;>
    simp [Prod.ext_iff, hi, hj]

private theorem cols_iff (p : Cell d e) (M : BoundedTable d e n) (c : Sums e) :
    (M p).val ≤ c p.2 ∧
      cols (entries (Function.update M p 0)) = c - Pi.single p.2 (M p).val ↔
      cols (entries M) = c := by
  rw [← cols_restore p M]
  generalize cols (entries (Function.update M p 0)) = z
  constructor
  · rintro ⟨hle, rfl⟩
    funext j
    by_cases hj : j = p.2
    · simpa [hj] using Nat.sub_add_cancel hle
    · simp [hj]
  · rintro rfl
    constructor
    · simp
    · funext j
      simp

private theorem zero_iff (p : Cell d e) (ps : List (Cell d e)) (hp : p ∉ ps)
    (M : BoundedTable d e n) :
    ZeroOn (p :: ps) (Function.update M p 0) ↔ ZeroOn ps M := by
  simp only [ZeroOn, List.forall_mem_cons, Function.update_self, true_and]
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  rw [Function.update_of_ne (show q ≠ p from fun h => hp (h ▸ hq))]

private def swapEntry (p : Cell d e) :
    Equiv.Perm (Fin (n+1) × BoundedTable d e n) where
  toFun x := (x.2 p, Function.update x.2 p x.1)
  invFun x := (x.2 p, Function.update x.2 p x.1)
  left_inv x := by simp [Function.update_idem]
  right_inv x := by simp [Function.update_idem]

private theorem swap_sum (p : Cell d e)
    (f : Fin (n+1) → BoundedTable d e n → ℤ[X]) :
    (∑ m, ∑ M, f m M) = ∑ M, ∑ m, f (M p) (Function.update M p m) := by
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (swapEntry p), Fintype.sum_prod_type_right]
  rfl

/-- Advance by one cell. Earlier tests still see zero at this cell. -/
theorem transition_snapshot (p : Cell d e) (ps : List (Cell d e)) (hp : p ∉ ps)
    (P : BoundedTable d e n → Prop) :
    transition n p (snapshot (p :: ps) P) =
      snapshot ps (fun M => P (Function.update M p 0)) := by
  funext c
  simp only [transition, snapshot, Finset.mul_sum, Finset.ite_sum_zero, mul_ite, mul_zero,
    ← ite_and]
  rw [swap_sum p]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Fintype.sum_eq_single 0]
  · refine if_congr ?_ (weight_restore p M) rfl
    rw [zero_iff _ _ hp, ← cols_iff p M]
    tauto
  · intro m hm
    have hnot : ¬ZeroOn (p :: ps) (Function.update M p m) := by
      intro h
      exact hm (by simpa using h p (by simp))
    simp [hnot]

end HookLean.RowDP
