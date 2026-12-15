import HookLean.PackedBitHookSetup
import HookLean.PackedBitTables
import HookLean.DenseWork

/-!
# Simultaneous hook list from prepared binary target bits

One scan is shared between children at every prefix. A pair of plans
incurs one setup charge and produces one full row of hook values.
-/

namespace HookLean.Packed.Bits

open Dense TreeWork

def distinguished (d e : Nat) : Fin (2*(d+e+1)) :=
  ⟨2*(d+e)+1, by omega⟩

theorem hook_sign (n : Nat) (a b : Paired.Axis) :
    (fun (t : Nat) (v : Int) =>
      withSign (phase (encodeAxis (bits n) a ++ encodeAxis (bits n) b) + t) v) =
    (fun (t : Nat) (v : Int) =>
      withSign ((a ++ b ++ Paired.hook n t).map Prod.snd).sum v) := by
  funext t v
  rw [encodeAxis_append, withSign, Nat.add_mod, phase_eq (show 0 < bits n from Nat.succ_pos _), ← Nat.add_mod]
  simp only [Paired.hook, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, withSign]

variable (p : Prices) (k n w : Nat) (size : Tape)

/-- Construct the common target buffer and run the tree of leg choices.
Both signs are computed without exponentiation. -/
def hookRow (a b : Axis) : (List Int × Nat) × Nat :=
  let hook := initialHook n size
  let columns := PlanWork.compileColumns a.length b.length 1
  let targets := prepare a b hook.1
  let vs := scanLegs p (8*k^2) (columns.1.map PlanWork.BinaryColumn.decode)
    targets.1 (distinguished a.length b.length) (bits n) n
  let xs := List.zipWith (fun t v => withSign (phase (a++b) + t) v) (List.range n) vs.1
  ((xs,vs.2 + xs.length * (p.phase + p.sign + p.emit)),
    setupCharge (a.length+b.length+1) w columns.2 targets.2 + hook.2)

theorem hookRow_encode (a b : Paired.Axis) :
    hookRow p k n w (encode (bits n) n) (encodeAxis (bits n) a) (encodeAxis (bits n) b) =
      (meterHooks p k a b n, termSetup (bits n) w a b (Paired.hook n 0) +
        (initialHook n (encode (bits n) n)).2) := by
  unfold hookRow
  dsimp only
  rw [encodeAxis_length, encodeAxis_length]
  simp only [termSetup, PlanWork.compileColumns_result, initialHook_eq, prepare_eq,
    scanLegs_pack, hook_sign, meterHooks]
  rfl

def addHookRow (s : Pair) (acc : List Int) : (List Int × Nat) × Nat :=
  let v := hookRow p k n w size s.1.2 s.2.2
  let xs := List.zipWith (fun x y => withSign (s.1.1 + s.2.1) x + y) v.1.1 acc
  ((xs, v.1.2 + xs.length * (p.sign + p.add + p.emit)), v.2)

theorem addHookRow_encode (s : Paired.PlanPair) (acc : List Int) :
    addHookRow p k n w (encode (bits n) n) (encodePairPlan (bits n) s) acc =
      (meterAddRow p k n s acc, pairSetup n w s) := by
  simp only [addHookRow, encodePairPlan, Prod.map, encodePlan, hookRow_encode, meterAddRow,
    pairSetup]

def batch : List Pair → (List Int × Nat) × Nat
  | [] => ((List.replicate n 0, n*p.emit),0)
  | s::ss =>
    let acc := batch ss
    let row := addHookRow p k n w size s acc.1.1
    ((row.1.1, acc.1.2 + row.1.2), row.2 + acc.2)

theorem batch_encode (xs : List Paired.PlanPair) :
    batch p k n w (encode (bits n) n) (xs.map (encodePairPlan (bits n))) =
      (meterBatch p k n xs, (xs.map (pairSetup n w)).sum) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, batch, ih, addHookRow_encode, List.sum_cons, meterBatch]

/-- The size is supplied as a padded tape alongside the two axes. -/
def hooks (a b : Axis) : List Int × Nat :=
  let ts := doubles a b
  let v := batch p k n w size ts.1
  (v.1.1, ts.2*w + v.2 + v.1.2)

theorem hooks_refines (a b : Paired.Axis) (hw : 32*bits n ≤ w) :
    let x := hooks p k n w (encode (bits n) n) (encodeAxis (bits n) a) (encodeAxis (bits n) b)
    let y := meterAllHooks p k a b n
    x.1 = y.1 ∧ x.2 ≤ PlanWork.hookSetup a b * w + y.2 := by
  simp only [hooks, doubles_eq, Prod.map, id_eq, PlanWork.doubles_result, batch_encode,
    meterAllHooks]
  exact ⟨trivial, Nat.add_le_add_right (doubles_setup_le n w hw a b) _⟩

end HookLean.Packed.Bits
