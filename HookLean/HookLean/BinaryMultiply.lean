import HookLean.BinaryAdd

/-!
# The multiplication interface

A multiplier consumes two fixed-width words and returns the low bits
of their product together with its charge. For the fast bound we
require the correctness and price guarantee together. As a concrete
example, the shift-and-add circuit below verifies the same interface
with a quadratic price.
-/

namespace HookLean.BinaryWord
open TreeWork

abbrev Multiplier := Nat → Word → Word → Word × Nat

/-- The semantics and price of a multiplication on a signed s-bit bus.
No condition is needed on the bits beyond the bus width. -/
def Contract (mul : Multiplier) (price : Nat → Nat) : Prop :=
  ∀ s : Nat, 0 < s → ∀ x y : Int,
    let p := mul s (encode s x) (encode s y)
    p.1 = encode s (x*y) ∧ p.2 ≤ price s

def FastMultiplier (mul : Multiplier) (C : Nat) :=
  Contract mul (fun s => C*s*bits s)

/-- Shift the product from the more significant rows, mask the
multiplicand by the next bit, and add. The charge includes a
linear allowance for reading, masking, shifting and writing. -/
def shiftAdd (ys : Word) : Word → Word × Nat
  | [] => ([],0)
  | x::xs =>
    let p := shiftAdd ys xs
    let w := xs.length+1
    let b := if x then ys.take w else List.replicate w false
    let z := add b (false::p.1)
    (z.1, p.2 + (z.2 + 10*w))

def schoolbook : Multiplier := fun _ xs ys => shiftAdd ys xs

theorem take_encode (x : Int) (s u : Nat) (hs : s ≤ u) :
    (encode u x).take s = encode s x := by
  induction s generalizing x u with
  | zero => simp [encode]
  | succ s ih =>
    cases u with
    | zero => omega
    | succ u => rw [encode, List.take_succ_cons, encode, ih _ _ (by omega)]

theorem shift_encode (x : Int) (s : Nat) :
    encode (s+1) (2*x) = false :: encode s x := by
  rw [encode, show low (2*x) = false by simp [low], show 2*x / 2 = x by omega]

theorem split_mul (x y : Int) :
    (if low x then y else 0) + 2*((x/2)*y) = x*y := by
  rw [← Int.mul_assoc]
  have h : x = (if low x then 1 else 0) + 2*(x/2) := by
    have := low_toInt x
    cases hx : low x <;> simp [hx] at * <;> omega
  calc
    _ = ((if low x then 1 else 0) + 2*(x/2))*y := by
      rw [Int.add_mul]
      split <;> simp
    _ = _ := congrArg (· * y) h.symm

theorem shiftAdd_spec (x y : Int) (s u : Nat) (hs : s ≤ u) :
    let p := shiftAdd (encode u y) (encode s x)
    p.1 = encode s (x*y) ∧ p.2 ≤ 20*s*s := by
  induction s generalizing x with
  | zero => simp [encode,shiftAdd]
  | succ s ih =>
    obtain ⟨he,hc⟩ := ih (x/2) (by omega)
    have hm : (if low x then (encode u y).take (s+1) else List.replicate (s+1) false) =
        encode (s+1) (if low x then y else 0) := by
      split
      · exact take_encode _ _ _ hs
      · exact (encode_zero _).symm
    rw [encode,shiftAdd]
    simp only [length_encode, hm, he, ← shift_encode, add_encode, split_mul, true_and]
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ 20, Nat.add_mul]
    omega

theorem schoolbook_contract : Contract schoolbook (fun s => 20*s*s) :=
  fun s _ x y => shiftAdd_spec x y s s (Nat.le_refl _)

end HookLean.BinaryWord
