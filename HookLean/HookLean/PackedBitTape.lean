import HookLean.PackedBitList
import HookLean.InputWord

/-!
# Direct and hook algorithms with a binary size tape

No integer size is needed by these entry points. The direct method
uses the length of the tape. The hook method first builds the zero
accumulators by doubling their list and including one more word when
the current bit is set. The same list controls the output traversal.
`Input.decode` occurs in the proof of its length only.
-/

namespace HookLean.BitModel

open BinaryWord TreeWork
open Packed hiding encode decode

namespace Index

def countWidth (k L : Nat) := (OutputBound.rate k + 2)*L

/-- The direct method uses only the number of input bits. -/
def pointAt (k L : Nat) (t : Bits.Triple) : (Word × Nat) × Nat :=
  let a := t.1.2
  let b := t.2.1.2
  let c := t.2.2.2
  let cols := PlanWork.compileColumns a.length b.length c.length
  let targets := Bits.prepare a b c
  let v := scanValue (addressBits k) (countWidth k L) L (8*k^2) cols.1 targets.1 L
  (signedOutput (countWidth k L) t v,
    Bits.setupCharge (a.length+b.length+c.length) (base k*L) cols.2 targets.2)

/-- Each step doubles the list for the more significant bits. -/
def seedWords (s : Nat) : Bits.Tape → List Word
  | [] => []
  | b::bs =>
    let xs := seedWords s bs
    let ys := xs ++ xs
    if b then List.replicate s false :: ys else ys

theorem seedWords_decode (s : Nat) (t : Bits.Tape) :
    seedWords s t = List.replicate (Input.decode t) (List.replicate s false) := by
  induction t with
  | nil => rfl
  | cons b bs ih =>
    rw [seedWords, ih, Input.decode, Nat.two_mul]
    cases b <;> simp [Bool.toNat, Nat.one_add, List.replicate_succ]

theorem seedWords_eq (s n : Nat) :
    seedWords s (Bits.encode (bits n) n) = List.replicate n (List.replicate s false) := by
  rw [seedWords_decode, Input.decode_bits]

/-- Select the first table for each available output position. -/
def selectPrefix : List Word → List TableBits → List TableBits
  | _::xs, y::ys => y::selectPrefix xs ys
  | _, _ => []

theorem selectPrefix_eq (xs : List Word) (ys : List TableBits) :
    selectPrefix xs ys = ys.take xs.length := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [selectPrefix, ih, List.length_cons, List.take_succ_cons]

/-- The accumulator list supplies the stopping condition. -/
def phaseTape (s I : Nat) (a : Bits.Axis) : Bool → List Word → List Word → List Word × Nat
  | t, _::ys, x::xs =>
    let p := phaseWord a
    let y := signWord s (p.1 ^^ t) x
    let z := emitWord y.1
    let rest := phaseTape s I a (!t) ys xs
    (z.1::rest.1, (p.2+y.2+z.2+2*I+6)+rest.2)
  | _, _, _ => ([],0)

theorem phaseTape_eq (s I : Nat) (a : Bits.Axis) (t : Bool) (ys xs : List Word) :
    phaseTape s I a t ys xs = phaseRow s I a t ys.length xs := by
  induction ys generalizing xs t with
  | nil => rfl
  | cons y ys ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp only [phaseTape, phaseRow, ih, List.length_cons]

def initialTape (t : Bits.Tape) (xs : List Word) : Bits.Axis × Nat :=
  let x := if xs.isEmpty then (t,1) else Bits.borrow t
  ([(x.1,List.replicate t.length false)], x.2 + 4*t.length + 2)

theorem initialTape_eq (t : Bits.Tape) (xs : List Word) :
    initialTape t xs = Bits.initialHook xs.length t := by
  cases xs <;> rfl

def legTape {m : Nat} (W s L D : Nat) (A : List (PlanWork.BinaryColumn m))
    (b : Bits.Buffer) (r : Fin m) (xs : List Word) : List Word × Nat :=
  let tree := scanNodes W s L D A b r L
  let out := Dense.meterMap (fun x => (entry s x, transfer W s + transfer W s))
    (selectPrefix xs tree.1)
  (out.1, tree.2 + out.2)

theorem legTape_eq {m : Nat} (W s L D : Nat) (A : List (PlanWork.BinaryColumn m))
    (b : Bits.Buffer) (r : Fin m) (xs : List Word) :
    legTape W s L D A b r xs = scanLegs W s L D A b r L xs.length := by
  simp only [legTape, selectPrefix_eq, scanLegs]

variable (k : Nat) (t : Bits.Tape) (xs : List Word)

def rowTape (a b : Bits.Axis) : (List Word × Nat) × Nat :=
  let hook := initialTape t xs
  let cols := PlanWork.compileColumns a.length b.length 1
  let targets := Bits.prepare a b hook.1
  let s := countWidth k t.length
  let vs := legTape (addressBits k) s t.length (8*k^2) cols.1
    targets.1 (Bits.distinguished a.length b.length) xs
  let row := phaseTape s t.length (a++b) false xs vs.1
  ((row.1,vs.2 + row.2),
    Bits.setupCharge (a.length+b.length+1) (base k*t.length) cols.2 targets.2 + hook.2)

theorem rowTape_eq {n : Nat} (ht : t.length = bits n) (hx : xs.length = n) (a b : Bits.Axis) :
    rowTape k t xs a b = rowWords k n t a b := by
  simp only [rowTape, initialTape_eq, legTape_eq, phaseTape_eq, ht, hx]
  rfl

def addRowTape (u : Bits.Pair) (acc : List Word) : (List Word × Nat) × Nat :=
  let v := rowTape k t xs u.1.2 u.2.2
  let neg := u.1.1.testBit 0 ^^ u.2.1.testBit 0
  let z := combineRow (countWidth k t.length) neg v.1.1 acc
  ((z.1,v.1.2 + z.2),v.2)

theorem addRowTape_eq {n : Nat} (ht : t.length = bits n) (hx : xs.length = n)
    (u : Bits.Pair) (acc : List Word) :
    addRowTape k t xs u acc = addRowWords k n t u acc := by
  simp only [addRowTape, rowTape_eq k t xs ht hx, ht]
  rfl

/-- The length in the base case below belongs only to the instrumented
charge. All data traversals use the initial list directly. -/
def batchTape : List Bits.Pair → (List Word × Nat) × Nat
  | [] => ((xs,xs.length*(countWidth k t.length+2)),0)
  | u::us =>
    let acc := batchTape us
    let row := addRowTape k t xs u acc.1.1
    ((row.1.1, acc.1.2 + row.1.2), row.2 + acc.2)

theorem batchTape_eq {n : Nat} (ht : t.length = bits n)
    (hx : xs = List.replicate n (List.replicate (OutputBound.width k n) false))
    (us : List Bits.Pair) :
    batchTape k t xs us = batchWords k n t us := by
  have hl : xs.length = n := by rw [hx, List.length_replicate]
  induction us with
  | nil =>
    rw [batchTape, hl, hx, ht]
    rfl
  | cons u us ih =>
    simp only [batchTape, ih, addRowTape_eq k t xs ht hl, batchWords]

end Index

open Index

def binarySingleTape (k : Nat) (a b c : Bits.Axis) (t : Bits.Tape) : Word × Nat :=
  aggregate (countWidth k t.length) (base k*t.length) (pointAt k t.length) a b c

theorem binarySingleTape_eq (k : Nat) (a b c : Bits.Axis) (n : Nat) :
    binarySingleTape k a b c (Bits.encode (bits n) n) = binarySingle k a b c n := by
  rw [binarySingleTape, Bits.encode_length]
  rfl

def binaryHooksTape (k : Nat) (a b : Bits.Axis) (t : Bits.Tape) : List Word × Nat :=
  let xs := seedWords (countWidth k t.length) t
  let ts := Bits.doubles a b
  let v := batchTape k t xs ts.1
  (v.1.1, ts.2*(base k*t.length) + v.2 + v.1.2)

theorem binaryHooksTape_eq (k : Nat) (a b : Bits.Axis) (n : Nat) :
    binaryHooksTape k a b (Bits.encode (bits n) n) = binaryHooks k a b n := by
  let t := Bits.encode (bits n) n
  have h : seedWords (countWidth k t.length) t =
      List.replicate n (List.replicate (OutputBound.width k n) false) := by
    unfold t
    rw [Bits.encode_length, seedWords_eq]
    rfl
  rw [binaryHooksTape]
  dsimp only
  rw [batchTape_eq k t _ (Bits.encode_length _ _) h, Bits.encode_length]
  rfl

end HookLean.BitModel
