import HookLean.PackedBitWords
import HookLean.SystemHooks

/-!
# Binary signs and accumulation of hook rows

The row phase alternates because every consecutive leg differs by one.
A single toggled bit supplies that part of the sign. There is no list
of large exponents. The outer determinant sign is applied by the binary
subtractor before the new row is added to the accumulator.
-/

namespace HookLean.BitModel.Index

open Dense BinaryWord
open Packed hiding encode decode

variable {W s m I U : Nat}

theorem toggle_parity (j : Nat) : (!j.testBit 0) = (j+1).testBit 0 := by
  rcases show j%2 = 0 ∨ j%2 = 1 by omega with h|h <;>
    simp [Nat.testBit_zero, Nat.add_mod j 1 2, h]

/-- The loop counter uses at most `I` bits. The charge also includes
two parity gates and the list operations at each output position. -/
def phaseRow (s I : Nat) (a : Bits.Axis) : Bool → Nat → List Word → List Word × Nat
  | t, n+1, x::xs =>
    let p := phaseWord a
    let y := signWord s (p.1 ^^ t) x
    let z := emitWord y.1
    let rest := phaseRow s I a (!t) n xs
    (z.1::rest.1, (p.2+y.2+z.2+2*I+6)+rest.2)
  | _, _, _ => ([],0)

theorem phaseRow_refines (hu : units W s m I ≤ U) (a : Bits.Axis) (ha : a.length ≤ m)
    (j n : Nat) (xs : List Int) :
    let ys := List.zipWith (fun t v => withSign (Bits.phase a + t) v) (List.range' j n) xs
    Refines (List.map (encode s)) (phaseRow s I a (j.testBit 0) n (xs.map (encode s)))
      (ys, ys.length * (U+U+U)) := by
  have hm := output_allowance hu
  have hi : 8*I ≤ U := by
    have : I ≤ (m+1)*I := Nat.le_mul_of_pos_left I (Nat.succ_pos m)
    have hu := piece_le hu
    unfold piece at hu
    omega
  induction n generalizing xs j with
  | zero => simp [Refines, phaseRow]
  | succ n ih =>
    cases xs with
    | nil => simp [Refines, phaseRow]
    | cons x xs =>
      have h := signWord_encode s (Bits.phase a+j) x
      obtain ⟨h₁,h₂⟩ := ih (j+1) xs
      simp only [Refines, List.map_cons, phaseRow, phaseWord_eq, toggle_parity, xor_low, h.1,
        emitWord_encode, List.range'_succ, List.zipWith_cons_cons, h₁, List.length_cons, true_and]
      rw [Nat.succ_mul _ (U+U+U), Nat.add_comm _ (U+U+U)]
      exact Nat.add_le_add (by omega) h₂

/-- Sign, add and emit one fixed-width word per row entry. The charge
includes the inversion-parity check and advancing both input lists. -/
def combineRow (s : Nat) (neg : Bool) : List Word → List Word → List Word × Nat
  | x::xs, y::ys =>
    let v := signWord s neg x
    let w := add v.1 y
    let z := emitWord w.1
    let rest := combineRow s neg xs ys
    (z.1::rest.1,(v.2+w.2+z.2+6)+rest.2)
  | _, _ => ([],0)

theorem combineRow_refines (hu : units W s m I ≤ U) (e : Nat) (xs ys : List Int) :
    let zs := List.zipWith (fun x y => withSign e x + y) xs ys
    Refines (List.map (encode s))
      (combineRow s (e.testBit 0) (xs.map (encode s)) (ys.map (encode s)))
      (zs,zs.length*(U+U+U)) := by
  have hm := output_allowance hu
  induction xs generalizing ys with
  | nil => simp [Refines, combineRow]
  | cons x xs ih =>
    cases ys with
    | nil => simp [Refines, combineRow]
    | cons y ys =>
      have h := signWord_encode s e x
      obtain ⟨h₁,h₂⟩ := ih ys
      simp only [Refines, List.map_cons, combineRow, h.1, add_encode, emitWord_encode,
        List.zipWith_cons_cons, h₁, List.length_cons, true_and]
      rw [Nat.succ_mul _ (U+U+U), Nat.add_comm _ (U+U+U)]
      exact Nat.add_le_add (by omega) h₂

end HookLean.BitModel.Index
