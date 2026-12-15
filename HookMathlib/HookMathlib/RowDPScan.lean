import HookMathlib.RowDPEntry

/-!
# Running the scalar recurrence in lexicographic order

All dependencies of each assignment have been written before they are
read. The actual coefficient scan uses integer addition and subtraction
only. Its invariant is the finite projection of the polynomial state.
-/

namespace HookLean.RowDP

open Hooks Polynomial Work
variable {d e n B : ℕ}

def scalarStart (e n : ℕ) : Store e n := fun k =>
  if values k.1 = 0 ∧ k.2.val = 0 then 1 else 0

theorem scalarStart_eq (e n : ℕ) : scalarStart e n = project n start := by
  funext k
  by_cases h : values k.1 = 0 <;> simp [scalarStart, project, start, h, coeff_one]

/-- Write every key once in the supplied order. -/
def scan (p : Cell d e) (U : Store e n) : List (Key e n) → Store e n → Work (Store e n)
  | [], V => ret V
  | k :: ks, V => (entryAt p U V k).seq fun x => scan p U ks (Function.update V k x)

private theorem before_lower (k : Key e n) (j : Fin (2*e)) (a : Fin (n+1))
    (hpos : 0 < (k.1 j).val) : ¬Before k (lower k.1 j,a) := by
  rintro (⟨i,hi⟩ | ⟨h,_⟩)
  · exact not_lt_of_ge (lower_le k.1 j i) hi
  · exact lower_ne k.1 j hpos h

/-- Keys outside the remaining suffix already have their final values. -/
theorem scan_verified (p : Cell d e) (U : State e) (ks : List (Key e n)) (V : Store e n)
    (hu : Small B U) (hv : Small B (transition n p U))
    (ho : ks.Pairwise Before)
    (hV : ∀ k ∉ ks, V k = project n (transition n p U) k) :
    (scan p (project n U) ks V).Verified (project n (transition n p U)) (2*ks.length) (2*B) := by
  induction ks generalizing V with
  | nil =>
    have h : V = project n (transition n p U) := funext fun k => hV k (by simp)
    rw [scan, h]
    exact ret_verified _ _ _
  | cons k ks ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp ho
    have hprev : 0 < (k.1 p.2).val → ∀ a, V (lower k.1 p.2,a) =
        project n (transition n p U) (lower k.1 p.2,a) := by
      intro hp a
      apply hV
      rw [List.mem_cons]
      rintro (h | h)
      · exact lower_ne k.1 p.2 hp (congrArg Prod.fst h.symm)
      · exact before_lower k p.2 a hp (hhead _ h)
    rw [scan, List.length_cons, Nat.mul_succ, Nat.add_comm _ 2]
    apply (entryAt_verified p U V k hu hv hprev).seq
    apply ih _ htail
    intro l hl
    by_cases h : l = k
    · simp [h]
    · rw [Function.update_of_ne h]
      exact hV _ (by simp [hl, h])

/-- Arithmetic budget for one cell, with zero overhead for guard instructions. -/
def cellBudget (e n : ℕ) : ℕ := 2 * (n+1)^(2*e+1)

def scalarStep (U : Store e n) : Op d e → Work (Store e n)
  | .cell p => scan p U (keys e n) 0
  | .test f => ret (fun k => if f (mass (values k.1)) then U k else 0)

theorem scalarStep_verified (op : Op d e) (U : State e)
    (hu : Small B U) (hv : Small B (step n U op)) :
    (scalarStep (project n U) op).Verified (project n (step n U op))
      (match op with | .cell _ => cellBudget e n | .test _ => 0) (2*B) := by
  cases op with
  | cell p =>
    rw [scalarStep, cellBudget, ← keys_length]
    exact scan_verified p U (keys e n) 0 hu hv (keys_before e n)
      (fun k hk => False.elim (hk (keys_mem k)))
  | test f =>
    have h : project n (step n U (Op.test (d := d) f)) =
        fun k => if f (mass (values k.1)) then project n U k else 0 := by
      funext k
      by_cases ht : f (mass (values k.1)) = true <;> simp [step, project, ht]
    rw [scalarStep, h]
    exact ret_verified _ _ _

def scalarRun : List (Op d e) → Store e n → Work (Store e n)
  | [], U => ret U
  | op :: ops, U => (scalarStep U op).seq (scalarRun ops)

theorem scalarRun_verified (ops : List (Op d e)) (hn : (pending ops).Nodup)
    (P : BoundedTable d e n → Prop) :
    (scalarRun ops (project n (snapshot (pending ops) P))).Verified
      (project n (run n ops (snapshot (pending ops) P)))
      ((pending ops).length * cellBudget e n) (2 * pairBound d e n) := by
  induction ops generalizing P with
  | nil => exact ret_verified _ _ _
  | cons op ops ih =>
    have h := scalarStep_verified op (n := n) _ (snapshot_bound (pending (op :: ops)) P)
      (by rw [step_snapshot _ _ hn]; exact snapshot_bound _ _)
    have hh := ih (pending_tail op ops hn) (advance P op)
    rw [← step_snapshot op ops hn P] at hh
    have hs := h.seq (f := scalarRun ops) hh
    refine hs.relax ?_ le_rfl
    cases op <;> simp [pending, Nat.add_mul, Nat.add_comm]

/-- Execute all row pairs for the given permutation. -/
def rowRun (e n : ℕ) (u : Coordinates d) (σ : Perm d) : Work (Store e n) :=
  scalarRun (schedule e u σ) (scalarStart e n)

theorem rowRun_verified (e n : ℕ) (u : Coordinates d) (σ : Perm d) :
    (rowRun e n u σ).Verified (project n (run n (schedule e u σ) start))
      (4*d*e * cellBudget e n) (2 * pairBound d e n) := by
  have h := scalarRun_verified (schedule e u σ) (schedule_nodup e u σ)
    (fun _ : BoundedTable d e n => True)
  rw [snapshot_all _ (schedule_all u σ), schedule_cells] at h
  rw [rowRun, scalarStart_eq]
  exact h

end HookLean.RowDP
