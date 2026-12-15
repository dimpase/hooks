import HookLean.DenseWork

/-!
# Exact counts of column scans

The counter for a processed parent is incremented once after each shared
scan. This measures the same quantity on the stored arrays as the parent
count of the abstract tree, including the sums over all determinant terms.
-/

namespace HookLean.Dense
open Carry Paired

theorem meterMap_exact {α β : Type} (f : α → β × Nat) (xs : List α) (c : Nat)
    (h : ∀ x, (f x).2 = c) : (meterMap f xs).2 = xs.length * c := by
  simp only [meterMap, List.map_map, Function.comp_def, h, List.map_const', List.sum_replicate_nat]

/-- Count one per processed digit in the direct method, one per parent
in the shared method. -/
def scans : Prices := {node := 1}

variable {m : Nat} (D : Nat) (A : List (Column m)) (b : Vec m)

private theorem basis_scans (w : Vec m) : (meterBasis scans D w).2 = 0 := by
  simpa only [show scans.slot = 0 by rfl, Nat.mul_zero, Nat.le_zero] using meterBasis_le scans D w

private theorem prepare_scans (vs : List (Column m)) (T : Array Int) :
    (meterPrepare scans D vs T).2 = 0 := by
  simpa only [show scans.slot = 0 by rfl, Nat.mul_zero, Nat.le_zero] using
    meterPrepare_le scans D vs T

private theorem finish_scans (j : Nat) (T : Array Int) : (meterFinish scans D b j T).2 = 0 := by
  simpa only [show scans.slot = 0 by rfl, Nat.mul_zero, Nat.le_zero] using
    meterFinish_le scans D b j T

theorem step_scans (j : Nat) (T : Array Int) : (meterStep scans D A b j T).2 = 1 := by
  simp only [meterStep, prepare_scans, finish_scans, show scans.filter = 0 by rfl,
    Nat.mul_zero]
  rfl

theorem table_scans (j : Nat) : (meterTable scans D A b j).2 = j := by
  induction j with
  | zero => exact basis_scans _ _
  | succ j ih => simp only [meterTable, ih, step_scans]

theorem split_scans (r : Fin m) (j : Nat) (x : StoredNode) :
    (meterSplit scans D A b r j x).2 = 1 := by
  simp only [meterSplit, prepare_scans, finish_scans, show scans.filter = 0 by rfl,
    Nat.mul_zero]
  rfl

theorem nodes_scans (r : Fin m) (j : Nat) : (meterNodes scans D A b r j).2 = 2^j-1 := by
  induction j with
  | zero => exact basis_scans _ _
  | succ j ih =>
    simp only [meterNodes, ih, meterMap_exact _ _ _ (split_scans D A b r j),
      meterNodes_result, nodes_length, Nat.pow_succ]
    have := Nat.two_pow_pos j
    omega

theorem legs_scans (r : Fin m) (j n : Nat) : (meterLegs scans D A b r j n).2 = 2^j-1 := by
  rw [meterLegs]
  dsimp only
  rw [meterMap_exact _ _ 0 (fun _ => rfl), Nat.mul_zero, Nat.add_zero, nodes_scans]

theorem signedTerm_scans (k n : Nat) (t : PlanTriple) :
    (meterSignedTerm scans k n t).2 = n.log2+1 := by
  simp only [meterSignedTerm, meterValue, table_scans, show scans.read = 0 by rfl,
    show scans.termExtra = 0 by rfl, Nat.add_zero]

theorem signedFormula_scans (k : Nat) (a b c : Axis) (n : Nat) :
    (meterSignedFormula scans k a b c n).2 =
      fact a.length * fact b.length * fact c.length * (n.log2+1) := by
  simp only [meterSignedFormula, meterMap_exact _ _ _ (signedTerm_scans k n), triple_count]

theorem hooks_scans (k : Nat) (a b : Axis) (n : Nat) :
    (meterHooks scans k a b n).2 = 2^(n.log2+1)-1 := by
  simp only [meterHooks, legs_scans, show scans.phase + scans.sign + scans.emit = 0 by rfl,
    Nat.mul_zero, Nat.add_zero]

theorem addRow_scans (k n : Nat) (t : PlanPair) (acc : List Int) :
    (meterAddRow scans k n t acc).2 = 2^(n.log2+1)-1 := by
  simp only [meterAddRow, hooks_scans, show scans.sign + scans.add + scans.emit = 0 by rfl,
    Nat.mul_zero, Nat.add_zero]

theorem batch_scans (k n : Nat) (ts : List PlanPair) :
    (meterBatch scans k n ts).2 = ts.length * (2^(n.log2+1)-1) := by
  induction ts with
  | nil => simp only [meterBatch, show scans.emit = 0 by rfl, Nat.mul_zero, List.length_nil,
      Nat.zero_mul]
  | cons t ts ih => simp only [meterBatch, addRow_scans, ih, List.length_cons, Nat.succ_mul]

theorem allHooks_scans (k : Nat) (a b : Axis) (n : Nat) :
    (meterAllHooks scans k a b n).2 = allParents a b n := by
  rw [meterAllHooks, batch_scans, pairs_length, plans_length, plans_length, allParents_eq]

theorem allHooks_scans_lt (k : Nat) (a b : Axis) {n : Nat} (hn : n ≠ 0) :
    (meterAllHooks scans k a b n).2 < fact a.length * fact b.length * (2*n) := by
  rw [allHooks_scans]
  exact allParents_lt a b hn

end HookLean.Dense
