import HookLean.BinaryWord
import HookLean.PackedBits

/-!
# Signed binary additions and subtractions

The same full adder used to prepare the unsigned input also handles
signed counts. The recurrence is on the available bits. It drops the
last carry, giving the low result bits for every pair of integers.
The signed width bounds allow recovering the exact result.
-/

namespace HookLean.BinaryWord
open Packed.Bits (fullAdder)

theorem fullAdder_spec (x y : Int) (c : Bool) :
    let z := fullAdder (low x) (low y) c
    z.1 = low (x+y+c.toInt) ∧
      (x+y+c.toInt)/2 = x/2 + y/2 + z.2.toInt := by
  have bit (t : Int) : t%2 = 0 ∨ t%2 = 1 := by omega
  rcases bit x with hx|hx <;> rcases bit y with hy|hy <;> cases c <;>
    simp [low,fullAdder,hx,hy, Bool.toInt] <;> omega

/-- At each stage the fixed-width circuit reads two bits, computes
the five gates of the full adder, writes a result bit and advances
both input heads. Subtraction also complements the second argument.
There is no terminal gate on a bus of width zero. -/
def adc (complement : Bool) : Word → Word → Bool → Word × Nat
  | x::xs, y::ys, c =>
    let z := fullAdder x (if complement then !y else y) c
    let r := adc complement xs ys z.2
    (z.1::r.1, r.2 + if complement then 12 else 10)
  | _, _, _ => ([],0)

def add (xs ys : Word) := adc false xs ys false
def sub (xs ys : Word) := adc true xs ys true

theorem adc_encode (s : Nat) (x y : Int) (c : Bool) :
    adc false (encode s x) (encode s y) c = (encode s (x+y+c.toInt), 10*s) := by
  induction s generalizing x y c with
  | zero => rfl
  | succ s ih =>
    obtain ⟨hs,hc⟩ := fullAdder_spec x y c
    rw [encode,encode,adc,encode]
    simp only [Bool.false_eq_true, ↓reduceIte, ih, hs, hc, Nat.mul_succ]

theorem add_encode (s : Nat) (x y : Int) :
    add (encode s x) (encode s y) = (encode s (x+y), 10*s) := by
  simpa [add] using adc_encode s x y false

theorem complement_low (y : Int) : (!low y) = low (-y-1) := by
  rcases show y%2 = 0 ∨ y%2 = 1 from by omega with h|h <;> simp [low,h] <;> omega

theorem adc_complement (s : Nat) (x y : Int) (c : Bool) :
    adc true (encode s x) (encode s y) c = (encode s (x+(-y-1)+c.toInt), 12*s) := by
  induction s generalizing x y c with
  | zero => rfl
  | succ s ih =>
    obtain ⟨hs,hc⟩ := fullAdder_spec x (-y-1) c
    rw [encode,encode,adc,encode]
    simp only [↓reduceIte, complement_low, ih, hs, hc, Nat.mul_succ,
      show (-y-1)/2 = -(y/2)-1 by omega]

theorem sub_encode (s : Nat) (x y : Int) :
    sub (encode s x) (encode s y) = (encode s (x-y), 12*s) := by
  rw [sub, adc_complement,show x+(-y-1)+true.toInt = x-y by simp [Bool.toInt]; omega]

theorem add_exact {s : Nat} {x y : Int} (h : TreeWork.bits (x+y).natAbs + 1 ≤ s) :
    decode (add (encode s x) (encode s y)).1 = x+y := by
  rw [add_encode]
  exact decode_encode h

theorem sub_exact {s : Nat} {x y : Int} (h : TreeWork.bits (x-y).natAbs + 1 ≤ s) :
    decode (sub (encode s x) (encode s y)).1 = x-y := by
  rw [sub_encode]
  exact decode_encode h

end HookLean.BinaryWord
