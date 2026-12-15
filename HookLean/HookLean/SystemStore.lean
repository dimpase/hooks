import HookLean.ForwardAdd

/-!
# Materialized scans with binary arithmetic and checked addresses

Every state is decoded a constant number of times per table pass.
Lifting the input and selecting both parity classes use three passes
over boxes of at most the temporary table size. The two selections
are charged against this common allowance, including skipped words.
-/

namespace HookLean.BitModel.Index
open Carry Dense PlanWork BinaryWord

variable {W D m s I U : Nat}

theorem sum_slots_le {n : Nat} (f g : Fin n → Nat) (C : Nat)
    (h : ∀ i, f i ≤ C + g i) :
    (List.ofFn f).sum ≤ n*C + (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := h 0
    have ht := ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)
    simp only [List.ofFn_succ, List.sum_cons, Nat.succ_mul]
    omega

/-- Decode each index, evaluate its entry and charge for writing the word. -/
def build (W s D : Nat) (F : Vec m → Word × Nat) : TableBits × Nat :=
  let cells := Array.ofFn fun i : Fin (D^m) =>
    let w := state W D i
    let x := F w.1
    (x.1, w.2 + transfer W s + x.2)
  (cells.map Prod.fst, (cells.toList.map Prod.snd).sum)

theorem build_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (F : Vec m → Word × Nat) (G : Vec m → Int × Nat)
    (h : ∀ w, (∀ i, w i < D) → Refines (encode s) (F w) (G w)) :
    Refines (pack s) (build W s D F) (meterStore (uniform U) D G) := by
  have he (i : Fin (D^m)) := h (Products.box D m i) (box_lt D hd.pos i)
  simp only [Refines, build, state_result hd.pos hd.digit hd.box, pack, meterStore,
    Array.map_ofFn, Function.comp_def, Array.toList_ofFn, List.map_ofFn, uniform]
  constructor
  · exact congrArg Array.ofFn (funext fun i => (he i).1)
  · exact sum_slots_le _ _ _ (fun i =>
      Nat.add_le_add (Nat.add_le_add (state_le (piece_le hu) i) (transfer_le (piece_le hu))) (he i).2)

def scan (W s D : Nat) : List (BinaryColumn m) → TableBits → TableBits × Nat
  | [], T => (T,0)
  | v::vs, T =>
    let t := scan W s D vs T
    let z := update W s D v t.1
    (z.1, t.2+z.2)

theorem scan_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (vs : List (BinaryColumn m)) (T : Array Int) :
    Refines (pack s) (scan W s D vs (pack s T))
      (meterScan (uniform U) D (vs.map BinaryColumn.decode) T) := by
  induction vs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    simp only [scan, List.map_cons, meterScan, ih.1]
    have h := update_refines hd hu v (meterScan (uniform U) D (vs.map BinaryColumn.decode) T).1
    exact ⟨h.1,Nat.add_le_add ih.2 h.2⟩

theorem Space.half (hd : Space W (2*D) m) : Space W D m :=
  hd.mono (by have := hd.pos; omega) (by omega)

open Forward

/-- Lift the carry table to the larger index box and update it once per
active column. -/
def prepare (W s D : Nat) (vs : List (BinaryColumn m)) (T : TableBits) :=
  let x := route W s (2*D) (D^m) (padAt (m := m) W D) T
  let y := scan W s (2*D) vs x.1
  (y.1, y.2+x.2)

/-- Either selection may have to pass over *all* temporary positions. -/
def selection (W s m I D : Nat) := (2*D)^m * (6*piece W s m I)

theorem prepare_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (vs : List (BinaryColumn m)) (T : Array Int) :
    let x := prepare W s D vs (pack s T)
    let y := meterPrepare (uniform U) D (vs.map BinaryColumn.decode) T
    x.1 = pack s y.1 ∧ x.2 + 2*selection W s m I D ≤ y.2 := by
  let G (w : Vec m) := (lookup D T w,U)
  have hp := pad_spec hd.half hd (by omega) s I T
  have hb : (meterStore (uniform U) (2*D) G).1 = Dense.store (2*D) (lookup (m := m) D T) :=
    meterStore_result ..
  have hs := scan_refines hd hu vs (meterStore (uniform U) (2*D) G).1
  have hl : selection W s m I D + 2*selection W s m I D ≤ (meterStore (uniform U) (2*D) G).2 := by
    apply Nat.le_trans _ (Nat.le_add_right ((2*D)^m * (U+U)) _)
    rw [selection, Nat.mul_left_comm 2, ← Nat.mul_add]
    apply Nat.mul_le_mul_left
    unfold units at hu
    omega
  have hcost := hs.2
  rw [hb] at hs
  simp only [prepare, hp.1]
  constructor
  · rw [hs.1, ← hb]
    rfl
  · rw [Nat.add_assoc, ← hb]
    exact Nat.add_le_add hcost (Nat.le_trans (Nat.add_le_add_right hp.2 _) hl)

/-- Materialize the chosen parity class in the smaller carry box. -/
def pickTable (W s I D : Nat) (b : Vec m) (T : TableBits) :=
  route W s D ((2*D)^m) (parityAt W I D b) T

theorem pickTable_refines (hd : Space W (2*D) m) (U I : Nat)
    (b : Vec m) (hb : ∀ i, b i ≤ 1) (T : Array Int) :
    (pickTable W s I D b (pack s T)).1 =
      pack s (meterFinish (uniform U) D b 0 T).1 ∧
    (pickTable W s I D b (pack s T)).2 ≤ selection W s m I D := by
  rw [meterFinish_result]
  exact parity_spec hd b hb s I T

def initial (W s D : Nat) (u : Vec m) := build W s D (basis W s u)

theorem initial_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (u : Vec m) (hu' : ∀ i, u i < 2^W) :
    Refines (pack s) (initial W s D u) (meterBasis (uniform U) D u) :=
  build_refines hd hu _ _ (fun w hw => basis_refines hu u w hu'
    (fun i => Nat.lt_trans (hw i) hd.digit))

end HookLean.BitModel.Index
