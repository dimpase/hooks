import HookMathlib.RowDPSnapshot

/-!
# Processing cells and testing running totals

Tests need no information about previous rows beyond the sum of the
column degrees. In the invariant, each test sees the completed matrix
with exactly the cells still to come masked out.
-/

namespace HookLean.RowDP

open Hooks Polynomial
open scoped Classical
variable {d e n : ℕ}

inductive Op (d e : ℕ) where
  | cell (p : Cell d e)
  | test (f : ℕ → Bool)

def pending : List (Op d e) → List (Cell d e)
  | [] => []
  | .cell p :: ops => p :: pending ops
  | .test _ :: ops => pending ops

def mask (ps : List (Cell d e)) (M : BoundedTable d e n) : BoundedTable d e n :=
  fun p => if p ∈ ps then 0 else M p

def passes : List (Op d e) → BoundedTable d e n → Prop
  | [], _ => True
  | .cell _ :: ops, M => passes ops M
  | .test f :: ops, M =>
    f (total (entries (mask (pending ops) M))) = true ∧ passes ops M

def mass (c : Sums e) : ℕ := ∑ j, c j

theorem mass_cols (M : Hooks.Table d e) : mass (cols M) = total M :=
  total_cols M

noncomputable section

def step (n : ℕ) (U : State e) : Op d e → State e
  | .cell p => transition n p U
  | .test f => fun c => if f (mass c) then U c else 0

def run (n : ℕ) (ops : List (Op d e)) (U : State e) : State e :=
  ops.foldl (step n) U

/-- The change in past constraints when a single instruction is executed. -/
def advance (P : BoundedTable d e n → Prop) : Op d e → BoundedTable d e n → Prop
  | .cell p, M => P (Function.update M p 0)
  | .test f, M => P M ∧ f (total (entries M)) = true

theorem step_snapshot (op : Op d e) (ops : List (Op d e))
    (hn : (pending (op :: ops)).Nodup) (P : BoundedTable d e n → Prop) :
    step n (snapshot (pending (op :: ops)) P) op = snapshot (pending ops) (advance P op) := by
  cases op with
  | cell p => exact transition_snapshot _ _ (List.nodup_cons.mp hn).1 _
  | test f =>
    funext c
    simp only [step, snapshot, pending, advance, Finset.ite_sum_zero]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hc : cols (entries M) = c
    · subst c
      by_cases hf : f (total (entries M)) = true <;> simp [mass_cols, hf]
    · simp [hc]

theorem pending_tail (op : Op d e) (ops : List (Op d e))
    (hn : (pending (op :: ops)).Nodup) : (pending ops).Nodup := by
  cases op with
  | cell _ => exact (List.nodup_cons.mp hn).2
  | test _ => exact hn

private theorem mask_cons (p : Cell d e) (ps : List (Cell d e)) (M : BoundedTable d e n) :
    Function.update (mask ps M) p 0 = mask (p :: ps) M := by
  funext q
  by_cases h : q = p <;> simp [mask, h]

theorem run_snapshot (ops : List (Op d e)) (hn : (pending ops).Nodup)
    (P : BoundedTable d e n → Prop) :
    run n ops (snapshot (pending ops) P) =
      snapshot [] (fun M => P (mask (pending ops) M) ∧ passes ops M) := by
  induction ops generalizing P with
  | nil =>
    have h : (fun M => P (mask (pending []) M) ∧ passes [] M) = P := by
      funext M
      have h0 : mask [] M = M := by funext p; simp [mask]
      simp [h0, pending, passes]
    rw [h]
    rfl
  | cons op ops ih =>
    change run n ops (step n (snapshot (pending (op :: ops)) P) op) = _
    rw [step_snapshot _ _ hn, ih (pending_tail op ops hn)]
    congr 1
    funext M
    cases op <;> simp [advance, mask_cons, pending, passes, and_assoc]

theorem run_start (n : ℕ) (ops : List (Op d e)) (hn : (pending ops).Nodup)
    (hall : ∀ p, p ∈ pending ops) (c : Sums e) :
    run n ops start c =
      ∑ M : BoundedTable d e n, if passes ops M ∧ cols (entries M) = c then weight M else 0 := by
  rw [← snapshot_all (n := n) _ hall, run_snapshot _ hn]
  simp [snapshot, ZeroOn]

end
end HookLean.RowDP
