import HookLean.InputAdd

/-!
# Computing the size and normalizing tape widths

Each diagonal box contributes its arm plus its leg plus one. Computing
that sum and combining it with the rest of the axis costs two variable
width additions. The resulting tape itself controls the padding scans.
They neither count down a large integer nor address bits by index.
-/

namespace HookLean.Input
open Packed.Bits TreeWork

/-- Compute the size from a single axis. The empty axis yields the
one-bit tape for zero. Each pair reserves four extra units for testing
and advancing through its fields and the surrounding list. -/
def gather : Axis → Tape × Nat
  | [] => ([false], 3)
  | (p,q)::ps =>
    let r := plus p q true
    let s := gather ps
    let u := plus r.1 s.1 false
    (u.1, u.2+r.2+s.2+4)

theorem gather_nonempty (a : Axis) : (gather a).1 ≠ [] := by
  induction a with
  | nil => decide
  | cons x xs ih => exact plus_nonempty _ _ _ ih

private theorem size_cons (x y : Nat) (xs : Paired.Axis) :
    Paired.size ((x,y)::xs) = x+y+1+Paired.size xs := by
  simp only [Paired.size, List.map_cons, List.sum_cons]

theorem gather_word {ps : Axis} {xs : Paired.Axis} (h : Represents ps xs) :
    Word (gather ps).1 (Paired.size xs) ∧
    (gather ps).2 ≤ xs.length * (32*bits (Paired.size xs)+12) + 3 := by
  induction h with
  | nil => exact ⟨word_encode 0, by decide⟩
  | @cons p q x y ps xs hp hq _ ih =>
    obtain ⟨hr,cr⟩ := plus_word hp hq true
    obtain ⟨hu,cu⟩ := plus_word hr ih.1 false
    simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at hr cr hu cu
    rw [gather, size_cons, List.length_cons, Nat.succ_mul]
    refine ⟨hu, ?_⟩
    have h₁ := bits_mono (Nat.le_add_right (x+y+1) (Paired.size xs))
    have h₂ := bits_mono (Nat.le_add_left (Paired.size xs) (x+y+1))
    have h₃ := Nat.le_trans ih.2 (Nat.add_le_add_right (Nat.mul_le_mul_left xs.length
      (Nat.add_le_add_right (Nat.mul_le_mul_left 32 h₂) 12)) 3)
    dsimp only
    omega

theorem gather_correct {ps : Axis} {xs : Paired.Axis} (h : Represents ps xs)
    {n : Nat} (hn : Paired.size xs = n) :
    (gather ps).1 = encode (bits n) n ∧ (gather ps).2 ≤ xs.length * (32*bits n+12) + 3 := by
  subst n
  exact ⟨(gather_word h).1.canonical (gather_nonempty ps), (gather_word h).2⟩

/-- The first tape supplies the width. Each digit reserves two end
tests, one read, one write and up to six tape head movements. -/
def pad : Tape → Tape → Tape × Nat
  | [], _ => ([],2)
  | _::clock, xs =>
    let r := pad clock xs.tail
    (xs.headD false :: r.1, r.2+10)

theorem pad_spec (clock xs : Tape) :
    pad clock xs = (encode clock.length (decode xs), 10*clock.length+2) := by
  induction clock generalizing xs with
  | nil => rfl
  | cons b clock ih =>
    rw [pad, ih, List.length_cons, encode, decode_low, decode_half]
    dsimp only
    congr 1

theorem pad_word {xs : Tape} {x : Nat} (h : Word xs x) (clock : Tape) (hw : bits x ≤ clock.length) :
    decode (pad clock xs).1 = x := by
  rw [pad_spec, h.value]
  exact decode_encode (Nat.lt_of_lt_of_le (lt_capacity x) (Nat.pow_le_pow_right (by decide) hw))

/-- Pad the two coordinates at each diagonal position. -/
def padAxis (clock : Tape) : Axis → Axis × Nat
  | [] => ([],1)
  | (p,q)::ps =>
    let x := pad clock p
    let y := pad clock q
    let r := padAxis clock ps
    ((x.1,y.1)::r.1, x.2+y.2+r.2+4)

theorem padAxis_spec (clock : Tape) {ps : Axis} {xs : Paired.Axis} (h : Represents ps xs) :
    padAxis clock ps = (encodeAxis clock.length xs, xs.length * (20*clock.length + 8) + 1) := by
  induction h with
  | nil => simp [padAxis, encodeAxis]
  | @cons p q x y ps xs hp hq _ ih =>
    rw [padAxis, pad_spec, pad_spec, hp.value, hq.value, ih, List.length_cons, Nat.succ_mul xs.length]
    dsimp only [encodeAxis, List.map_cons, encodePair]
    congr 1
    omega

end HookLean.Input
