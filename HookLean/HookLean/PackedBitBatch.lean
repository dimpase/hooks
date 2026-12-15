import HookLean.PackedBitRows

/-!
# Binary hook rows and the signed batch

Each plan pair uses its own binary target buffer. The computation reads
the shared tree in increasing leg order and adds the resulting signed
row to a fixed-width list of accumulators.
-/

namespace HookLean.BitModel.Index

open BinaryWord TreeWork
open Packed hiding encode decode

variable (k n : Nat) (size : Bits.Tape)

def rowWords (a b : Bits.Axis) : (List Word × Nat) × Nat :=
  let hook := Bits.initialHook n size
  let cols := PlanWork.compileColumns a.length b.length 1
  let targets := Bits.prepare a b hook.1
  let s := OutputBound.width k n
  let vs := scanLegs (addressBits k) s (bits n) (8*k^2) cols.1
    targets.1 (Bits.distinguished a.length b.length) (bits n) n
  let row := phaseRow s (bits n) (a++b) false n vs.1
  ((row.1,vs.2 + row.2),
    Bits.setupCharge (a.length+b.length+1) (word k n) cols.2 targets.2 + hook.2)

theorem rowWords_refines (hk : 0 < k) (a b : Bits.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) :
    let x := rowWords k n size a b
    let y := Bits.hookRow (uniform (word k n)) k n (word k n) size a b
    Refines (List.map (encode (OutputBound.width k n))) x.1 y.1 ∧ x.2 = y.2 := by
  have hm : 2*(a.length+b.length+1) ≤ 6*k := by omega
  have hu := units_word k n hm
  have h := scanLegs_refines (temp_space hk hm) hu
    (PlanWork.compileColumns a.length b.length 1).1
    (Bits.prepare a b (Bits.initialHook n size).1).1
    (Bits.distinguished a.length b.length) (bits n) n
  have h' := phaseRow_refines hu (a++b) (by rw [List.length_append]; omega)
    0 n (Bits.scanLegs (uniform (word k n)) (8*k^2)
      ((PlanWork.compileColumns a.length b.length 1).1.map PlanWork.BinaryColumn.decode)
      (Bits.prepare a b (Bits.initialHook n size).1).1
      (Bits.distinguished a.length b.length) (bits n) n).1
  simp only [rowWords, Bits.hookRow, h.1, List.range_eq_range']
  exact ⟨⟨h'.1, Nat.add_le_add h.2 h'.2⟩,trivial⟩

def addRowWords (t : Bits.Pair) (acc : List Word) : (List Word × Nat) × Nat :=
  let v := rowWords k n size t.1.2 t.2.2
  let neg := t.1.1.testBit 0 ^^ t.2.1.testBit 0
  let z := combineRow (OutputBound.width k n) neg v.1.1 acc
  ((z.1,v.1.2 + z.2),v.2)

theorem addRowWords_refines (hk : 0 < k) (t : Bits.Pair)
    (hd : t.1.2.length ≤ k) (he : t.2.2.length ≤ k) (acc : List Int) :
    let x := addRowWords k n size t (acc.map (encode (OutputBound.width k n)))
    let y := Bits.addHookRow (uniform (word k n)) k n (word k n) size t acc
    Refines (List.map (encode (OutputBound.width k n))) x.1 y.1 ∧ x.2 = y.2 := by
  have h := rowWords_refines k n size hk t.1.2 t.2.2 hd he
  have h' := combineRow_refines (units_word k n (Nat.le_refl _)) (t.1.1+t.2.1)
    (Bits.hookRow (uniform (word k n)) k n (word k n) size t.1.2 t.2.2).1.1 acc
  simp only [addRowWords, Bits.addHookRow, h.1.1, xor_low]
  exact ⟨⟨h'.1, Nat.add_le_add h.1.2 h'.2⟩,h.2⟩

def batchWords : List Bits.Pair → (List Word × Nat) × Nat
  | [] =>
    let s := OutputBound.width k n
    ((List.replicate n (List.replicate s false), n*(s+2)),0)
  | t::ts =>
    let acc := batchWords ts
    let row := addRowWords k n size t acc.1.1
    ((row.1.1, acc.1.2 + row.1.2), row.2 + acc.2)

theorem batchWords_refines (hk : 0 < k) (ts : List Bits.Pair)
    (ht : ∀ t ∈ ts, t.1.2.length ≤ k ∧ t.2.2.length ≤ k) :
    let x := batchWords k n size ts
    let y := Bits.batch (uniform (word k n)) k n (word k n) size ts
    Refines (List.map (encode (OutputBound.width k n))) x.1 y.1 ∧ x.2 = y.2 := by
  induction ts with
  | nil =>
    have h := output_allowance (units_word k n (Nat.le_refl _))
    simp only [batchWords, Bits.batch, Refines, List.map_replicate, encode_zero,
      uniform, true_and, and_true]
    exact Nat.mul_le_mul_left _ (by omega)
  | cons t ts ih =>
    specialize ih (fun x hx => ht x (List.mem_cons_of_mem _ hx))
    obtain ⟨hd,he⟩ := ht t List.mem_cons_self
    have h := addRowWords_refines k n size hk t hd he
      (Bits.batch (uniform (word k n)) k n (word k n) size ts).1.1
    rw [batchWords, Bits.batch]
    dsimp only
    rw [ih.1.1]
    exact ⟨⟨h.1.1, Nat.add_le_add ih.1.2 h.1.2⟩,by rw [h.2,ih.2]⟩

/-- The binary size tape is supplied alongside the axes. -/
def listWords (a b : Bits.Axis) : List Word × Nat :=
  let ts := Bits.doubles a b
  let v := batchWords k n size ts.1
  (v.1.1, ts.2*word k n + v.2 + v.1.2)

theorem listWords_refines (hk : 0 < k) (a b : Bits.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) :
    Refines (List.map (encode (OutputBound.width k n))) (listWords k n size a b)
      (Bits.hooks (uniform (word k n)) k n (word k n) size a b) := by
  have h := batchWords_refines k n size hk (Bits.doubles a b).1 (by
    intro t ht
    obtain ⟨hx,hy⟩ := pair_lengths ht
    exact ⟨Nat.le_trans (Nat.le_of_eq hx) hd,Nat.le_trans (Nat.le_of_eq hy) he⟩)
  exact ⟨h.1.1, Nat.add_le_add (Nat.add_le_add_left (Nat.le_of_eq h.2) _) h.1.2⟩

end HookLean.BitModel.Index
