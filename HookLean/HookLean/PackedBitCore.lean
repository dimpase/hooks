import HookLean.PackedBitSetup
import HookLean.PackedProduct

/-!
# Stored digit products from binary plans

The entry point `solveWith` receives tapes and a balanced product
routine. It enumerates the binary plans, constructs the columns and
target rows for each plan, uses only indexed reads of the prepared
target rows during the digit scans, and applies both signs by parity.
-/

namespace HookLean.Packed

open Paired Dense StateBound TreeWork

/-- The two kinds of signs, zero-entry read, signed accumulation and
materialization of one result. -/
def finishCost (out : Prices) :=
  out.phase + out.sign + out.sign + out.read + out.add + out.emit

/-- A product routine takes the matrix order, number of columns in the
carry system, and the stored matrices in increasing digit order. -/
abbrev Routine := Nat → Nat → List Matrix → Matrix × Nat

def ProductRefines (product : Routine) (price : Nat → Nat) (L : Nat) : Prop :=
  ∀ (q m : Nat) (c : Fin q → Carry.Vec m), Function.Injective c →
    ∀ (A : List (Carry.Column m)) (b : Carry.Vec m),
      let X := (Products.matrices c A b L).map encode
      let y := product q A.length X
      let z := tree q price A.length X
      y.1 = z.1 ∧ y.2 ≤ z.2

variable (p out : Prices) (product : Routine) (price : Nat → Nat) (k : Nat) (hk : 0 < k)

/-- One evaluation from already stored columns and target rows. -/
def execute {m : Nat} (k : Nat) (hk : 0 < k) (L e : Nat) (T : Bits.Buffer)
    (A : List (Carry.Column m)) : Int × Nat :=
  let D := 8*k^2
  let z : Fin (D^m) := ⟨0,Nat.pow_pos (width_pos hk)⟩
  let inputs := leavesFrom p D A T L
  let result := product (D^m) A.length inputs.1
  let v := decode (D^m) result.1 z z
  (withSign e v, inputs.2 + result.2 + finishCost out)

include hk

theorem execute_refines {m : Nat} (L e : Nat) (A : List (Carry.Column m))
    (b : Carry.Vec m) (hp : ProductRefines product price L) :
    let x := execute p out product k hk L e (Bits.pack b L) A
    let y := execute p out (fun q => tree q price) k hk L e (Bits.pack b L) A
    x.1 = y.1 ∧ x.2 ≤ y.2 := by
  have h := hp _ _ (Products.box (8*k^2) m)
    (Products.box_injective _ _ (width_pos hk)) A b
  have he := leaves_result p _ A b (width_pos hk) L
  unfold leaves at he
  simp only [execute, he]
  exact ⟨congrArg (fun M => withSign e (decode _ M ⟨0,Nat.pow_pos (width_pos hk)⟩
    ⟨0,Nat.pow_pos (width_pos hk)⟩)) h.1,
    Nat.add_le_add_right (Nat.add_le_add_left h.2 _) _⟩

/-- The two charges are kept separate. The first one covers the table
algorithm, and the second one covers compilation and target preparation. -/
def runStored (k : Nat) (hk : 0 < k) (a b c : Bits.Axis) (n w : Nat) : (Int × Nat) × Nat :=
  let columns := PlanWork.compileColumns a.length b.length c.length
  let targets := Bits.prepare a b c
  let answer := execute p out product k hk (bits n) (Bits.phase (a++b++c)) targets.1
    (columns.1.map PlanWork.BinaryColumn.decode)
  (answer, Bits.setupCharge (a.length+b.length+c.length) w columns.2 targets.2)

/-- Mathematical specification before encoding the inputs. -/
def runNat (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Int × Nat :=
  execute p out product k hk (bits n) ((a++b++c).map Prod.snd).sum
    (Bits.pack (rhs a b c) (bits n)) (system a.length b.length c.length)

theorem runStored_encode (a b c : Axis) (n w : Nat) :
    runStored p out product k hk (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n w =
      (runNat p out product k hk a b c n, Bits.termSetup (bits n) w a b c) := by
  unfold runStored
  dsimp only
  rw [Bits.encodeAxis_length, Bits.encodeAxis_length, Bits.encodeAxis_length]
  simp only [Bits.termSetup, PlanWork.compileColumns_result, Bits.prepare_eq,
    runNat, execute, Bits.phase_sign (show 0 < bits n from Nat.succ_pos _)]

def signedWith (k : Nat) (hk : 0 < k) (n w : Nat) (s : Bits.Triple) : (Int × Nat) × Nat :=
  let v := runStored p out product k hk s.1.2 s.2.1.2 s.2.2.2 n w
  ((withSign (s.1.1 + s.2.1.1 + s.2.2.1) v.1.1, v.1.2), v.2)

def signedNat (k : Nat) (hk : 0 < k) (n : Nat) (s : PlanTriple) : Int × Nat :=
  let v := runNat p out product k hk s.1.2 s.2.1.2 s.2.2.2 n
  (withSign (s.1.1 + s.2.1.1 + s.2.2.1) v.1, v.2)

theorem signedWith_encode (n w : Nat) (s : PlanTriple) :
    signedWith p out product k hk n w (Bits.encodeTriple (bits n) s) =
      (signedNat p out product k hk n s, Bits.tripleSetup (bits n) w s) := by
  simp only [signedWith, Bits.encodeTriple, Bits.encodePairPlan, Prod.map, Bits.encodePlan,
    runStored_encode, signedNat, Bits.tripleSetup]

/-- End-to-end binary input algorithm. Enumeration and target compilation
are carried out once, and their charges are included in the result. -/
def solveWith (k : Nat) (hk : 0 < k) (a b c : Bits.Axis) (n w : Nat) : Int × Nat :=
  let ts := Bits.triples a b c
  let vs := ts.1.map (signedWith p out product k hk n w)
  ((vs.map (fun x => x.1.1)).sum,
    ts.2*w + (vs.map Prod.snd).sum + (vs.map (fun x => x.1.2)).sum)

/-- Specialize the product routine to the stored balanced tree. -/
def solveBits (k : Nat) (hk : 0 < k) (a b c : Bits.Axis) (n w : Nat) : Int × Nat :=
  solveWith p out (fun q => tree q price) k hk a b c n w

theorem solveWith_encode (a b c : Axis) (n w : Nat) :
    solveWith p out product k hk (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n w =
      let ts := Bits.planTriples a b c
      let vs := ts.map (signedNat p out product k hk n)
      ((vs.map Prod.fst).sum, (PlanWork.triples a b c).2*w +
        (ts.map (Bits.tripleSetup (bits n) w)).sum + (vs.map Prod.snd).sum) := by
  simp only [solveWith, Bits.triples_eq, Prod.map, id_eq, PlanWork.triples_result,
    List.map_map, Function.comp_def, signedWith_encode, Bits.planTriples]

omit hk in
private theorem sum_refines {α : Type} (f g : α → Int × Nat) (xs : List α)
    (h : ∀ x, (f x).1 = (g x).1 ∧ (f x).2 ≤ (g x).2) :
    ((xs.map f).map Prod.fst).sum = ((xs.map g).map Prod.fst).sum ∧
    ((xs.map f).map Prod.snd).sum ≤ ((xs.map g).map Prod.snd).sum := by
  induction xs with
  | nil => exact ⟨rfl, Nat.le_refl _⟩
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ⟨by rw [(h x).1, ih.1], Nat.add_le_add (h x).2 ih.2⟩

/-- A faster implementation of the product routine can be substituted
without changing the answer or increasing the total charge. -/
theorem solveWith_refines (a b c : Axis) (n w : Nat) (hp : ProductRefines product price (bits n)) :
    let x := solveWith p out product k hk (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n w
    let y := solveBits p out price k hk (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n w
    x.1 = y.1 ∧ x.2 ≤ y.2 := by
  simp only [solveBits, solveWith_encode]
  suffices h : ∀ s, (signedNat p out product k hk n s).1 =
      (signedNat p out (fun q => tree q price) k hk n s).1 ∧
      (signedNat p out product k hk n s).2 ≤
      (signedNat p out (fun q => tree q price) k hk n s).2 by
    obtain ⟨hx,hy⟩ := sum_refines _ _ (Bits.planTriples a b c) h
    exact ⟨hx, Nat.add_le_add_left hy _⟩
  intro s
  simp only [signedNat, runNat]
  have h := execute_refines p out product price k hk (bits n)
    ((s.1.2++s.2.1.2++s.2.2.2).map Prod.snd).sum
    (system s.1.2.length s.2.1.2.length s.2.2.2.length) (rhs s.1.2 s.2.1.2 s.2.2.2) hp
  exact ⟨congrArg (withSign _) h.1, h.2⟩

end HookLean.Packed
