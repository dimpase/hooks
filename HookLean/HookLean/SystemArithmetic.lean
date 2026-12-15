import HookLean.BitModel
import HookLean.PackedBits

/-!
# Binary arithmetic for small indices

Numbers here denote streams of at most `W` bits, with the low bit first.
The primitive tape operations are taking off one bit (`testBit 0`, `/2`)
and putting one bit back (`d + 2*t`). These include reading or writing
the bit. A full adder takes five gates. A full subtractor takes seven
including the inversions. We charge two reads, two input advances,
one write and the gates, so ten for an addition digit and twelve for
a subtraction digit. The final carry or borrow is one bit.

Horner multiplication reads one bit of the multiplier at a time, adding
a masked multiplicand. Long division uses a trial subtraction and selects
the old or new remainder with a bitwise multiplexer. Neither algorithm
calls multi-bit multiplication or division on the index registers.
-/

namespace HookLean.BitModel.Index

/-- The borrow out is set if the low-bit subtraction needs a higher bit. -/
def subtractBit (x y c : Bool) : Bool × Bool :=
  let s := x ^^ y
  (s ^^ c, (!x && y) || (!s && c))

open Packed.Bits (fullAdder)

theorem subtractBit_spec (x y : Nat) (c : Bool) :
    let z := subtractBit (x.testBit 0) (y.testBit 0) c
    x%2 + 2*z.2.toNat = y%2 + c.toNat + z.1.toNat := by
  simp only [Nat.testBit_zero]
  by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;> cases c <;>
    simp [subtractBit, hx, hy] <;> omega

theorem addBit_spec (x y : Nat) (c : Bool) :
    let z := fullAdder (x.testBit 0) (y.testBit 0) c
    x%2 + y%2 + c.toNat = z.1.toNat + 2*z.2.toNat := by
  simp only [Nat.testBit_zero]
  by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;> cases c <;>
    simp [fullAdder, hx, hy] <;> omega

/-- Addition with one extra bit for a possible final carry. -/
def plus : Nat → Nat → Nat → Bool → Nat × Nat
  | 0, _, _, c => (c.toNat,1)
  | W+1, x, y, c =>
    let b := fullAdder (x.testBit 0) (y.testBit 0) c
    let t := plus W (x/2) (y/2) b.2
    (b.1.toNat + 2*t.1, t.2 + 10)

/-- The low `W` bits of the difference and a final borrow. -/
def minus : Nat → Nat → Nat → Bool → (Nat × Bool) × Nat
  | 0, _, _, c => ((0,c),1)
  | W+1, x, y, c =>
    let b := subtractBit (x.testBit 0) (y.testBit 0) c
    let t := minus W (x/2) (y/2) b.2
    ((b.1.toNat + 2*t.1.1, t.1.2), t.2 + 12)

variable {W L x y D : Nat}

private theorem tail_lt (h : x < 2^(L+1)) : x / 2 < 2^L :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [← Nat.pow_succ])

theorem plus_eq (hx : x < 2^W) (hy : y < 2^W) (c : Bool) :
    plus W x y c = (x+y+c.toNat,10*W+1) := by
  induction W generalizing x y c with
  | zero =>
    rw [Nat.pow_zero] at hx hy
    simp [plus, show x = 0 by omega, show y = 0 by omega]
  | succ W ih =>
    have h := addBit_spec x y c
    dsimp only at h
    rw [plus]
    dsimp only
    rw [ih (tail_lt hx) (tail_lt hy)]
    apply Prod.ext <;> dsimp only <;> omega

theorem minus_cost (W x y : Nat) (c : Bool) :
    (minus W x y c).2 = 12*W+1 := by
  induction W generalizing x y c with
  | zero => rfl
  | succ W ih => simp only [minus, ih]; omega

theorem minus_spec (hx : x < 2^W) (hy : y < 2^W) (c : Bool) :
    let z := (minus W x y c).1
    z.1 < 2^W ∧ x + 2^W*z.2.toNat = y + c.toNat + z.1 := by
  induction W generalizing x y c with
  | zero =>
    rw [Nat.pow_zero] at hx hy
    simp [minus, show x = 0 by omega, show y = 0 by omega]
  | succ W ih =>
    let b := subtractBit (x.testBit 0) (y.testBit 0) c
    have h : x%2 + 2*b.2.toNat = y%2 + c.toNat + b.1.toNat := subtractBit_spec _ _ _
    have ht := ih (tail_lt hx) (tail_lt hy) b.2
    have hb : b.1.toNat ≤ 1 := by cases b.1 <;> decide
    dsimp only at ht
    rw [minus, Nat.pow_succ]
    dsimp only
    rw [Nat.mul_right_comm (2^W) 2]
    unfold b at *
    omega

/-- The borrow bit compares unsigned inputs. If the comparison succeeds,
the same pass has already computed their difference. -/
theorem minus_result (hx : x < 2^W) (hy : y < 2^W) :
    (minus W x y false).1.2 = decide (x < y) ∧
    (y ≤ x → (minus W x y false).1.1 = x - y) := by
  have h := minus_spec hx hy false
  dsimp only at h
  cases hb : (minus W x y false).1.2 <;> rw [hb] at h <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at h
  · rw [decide_eq_false (by omega)]
    exact ⟨rfl, by omega⟩
  · rw [decide_eq_true (by omega)]
    exact ⟨rfl, by omega⟩

/-- Read `L` multiplier bits. A shift, a masked copy of `W` bits and
an addition use at most `12*W+6` operations per digit. -/
def times (W : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0,1)
  | L+1, x, y =>
    let t := times W L x (y/2)
    let z := plus W (2*t.1) (if y.testBit 0 then x else 0) false
    (z.1, t.2 + z.2 + (2*W+5))

theorem plus_cost (W x y : Nat) (c : Bool) : (plus W x y c).2 = 10*W+1 := by
  induction W generalizing x y c with
  | zero => rfl
  | succ W ih => simp only [plus, ih]; omega

theorem times_cost (W L x y : Nat) :
    (times W L x y).2 = L*(12*W+6)+1 := by
  induction L generalizing y with
  | zero => simp [times]
  | succ L ih => simp only [times, ih, plus_cost, Nat.succ_mul]; omega

private theorem shift_mul (x y : Nat) :
    2*(x*(y/2)) + (if y.testBit 0 then x else 0) = x*y := by
  have h : (if y.testBit 0 then x else 0) = x*(y%2) := by
    rw [Nat.testBit_zero]
    by_cases hy : y%2 = 1
    · simp [hy]
    · simp [show y%2 = 0 by omega]
  rw [h, Nat.mul_left_comm 2, ← Nat.mul_add, Nat.div_add_mod]

theorem times_result (hx : x < 2^W) (hy : y < 2^L) (hxy : x*y < 2^W) :
    (times W L x y).1 = x*y := by
  induction L generalizing y with
  | zero => simp [times, show y = 0 by rw [Nat.pow_zero] at hy; omega]
  | succ L ih =>
    have hs := shift_mul x y
    have h₁ : 2*(x*(y/2)) < 2^W := by omega
    have h₂ : (if y.testBit 0 then x else 0) < 2^W := by split <;> omega
    rw [times]
    dsimp only
    rw [ih (tail_lt hy) (by omega), plus_eq h₁ h₂]
    exact hs

/-- A successful trial subtraction emits a quotient one. Otherwise we keep
the unsubtracted remainder. The selection and shifts cost `6*W+7` per bit
in addition to the subtraction. -/
def divide (W D : Nat) : Nat → Nat → (Nat × Nat) × Nat
  | 0, _ => ((0,0),1)
  | L+1, x =>
    let t := divide W D L (x/2)
    let u := (x.testBit 0).toNat + 2*t.1.2
    let z := minus W u D false
    let q := (!z.1.2).toNat + 2*t.1.1
    let r := if z.1.2 then u else z.1.1
    ((q,r), t.2 + z.2 + (6*W+7))

theorem divide_cost (W D L x : Nat) :
    (divide W D L x).2 = L*(18*W+8)+1 := by
  induction L generalizing x with
  | zero => simp [divide]
  | succ L ih => simp only [divide, ih, minus_cost, Nat.succ_mul]; omega

theorem divide_result (hd : 0 < D) (hD : D < 2^W) (hl : L ≤ W) (hx : x < 2^L) :
    (divide W D L x).1 = (x / D, x % D) := by
  induction L generalizing x with
  | zero => simp [divide, show x = 0 by rw [Nat.pow_zero] at hx; omega]
  | succ L ih =>
    let u := x%2 + 2*(x/2%D)
    have hu : u + D*(2*(x/2/D)) = x := by
      unfold u
      rw [Nat.mul_left_comm D 2, Nat.add_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mod_add_div]
    have huW : u < 2^W := Nat.lt_of_le_of_lt (by omega : u ≤ x)
      (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hl))
    have huD : u < 2*D := by
      have := Nat.mod_lt (x/2) hd
      unfold u
      omega
    have hs := minus_result huW hD
    rw [divide]
    dsimp only
    rw [ih (by omega) (tail_lt hx)]
    simp only [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one]
    by_cases h : u < D
    · obtain ⟨hq,hr⟩ := (Nat.div_mod_unique hd).mpr ⟨hu,h⟩
      rw [decide_eq_true h] at hs
      dsimp only [u] at hs hr
      simp only [hs.1, Bool.not_true, Bool.toNat_false, Nat.zero_add, ↓reduceIte, hq, hr]
    · have hq : u-D + D*(1 + 2*(x/2/D)) = x := by
        rw [Nat.mul_add, Nat.mul_one]
        omega
      obtain ⟨h₁,h₂⟩ := (Nat.div_mod_unique hd).mpr ⟨hq,by omega⟩
      have he := hs.2 (Nat.le_of_not_gt h)
      rw [decide_eq_false h] at hs
      dsimp only [u] at hs he h₂
      simp only [hs.1, he, Bool.not_false, Bool.toNat_true, Bool.false_eq_true, ↓reduceIte, h₁, h₂]

end HookLean.BitModel.Index
