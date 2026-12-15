import HookLean.KaratsubaWords

/-!
# Recombining the three products

The middle coefficient is obtained by two subtractions. All four
additions and subtractions take place modulo 2^(4m). The final product
fits that width, even when either half-sum needs an extra bit.
-/

namespace HookLean.BinaryWord.Karatsuba

/-- Resize, compute the middle coefficient, then add its shift and
the high product's shift. Besides the arithmetic, the allowance covers
three padded copies, two shifts, routing the words and loop control. -/
def combine (m : Nat) (lo hi both : Word) : Word × Nat :=
  let s := 4*m
  let p := resize s lo
  let q := resize s hi
  let a := sub (resize s both) p
  let b := sub a.1 q
  let u := add p (shift s m b.1)
  let z := add u.1 (shift s (2*m) q)
  (z.1, a.2 + b.2 + u.2 + z.2 + 512*(m+1))

private theorem identity (B a b c d : Int) :
    a*c + B*((a+b)*(c+d) - a*c - b*d) + B*B*(b*d) =
      (a+B*b)*(c+B*d) := by grind

theorem combine_spec {m : Nat} (lo hi both : Word) (a b c d : Nat)
    (hl : Input.decode lo = a*c) (hh : Input.decode hi = b*d)
    (hs : Input.decode both = (a+b)*(c+d)) :
    (combine m lo hi both).1 = encode (4*m) (↑((a+2^m*b)*(c+2^m*d) : Nat)) ∧
      (combine m lo hi both).2 ≤ 688*(m+1) := by
  simp only [combine, resize_eq, hl, hh, hs, sub_encode, shift_eq, add_encode]
  constructor
  · simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_pow, Int.cast_ofNat_Int,
      Nat.two_mul m, Int.pow_add, identity]
  · omega

/-- The bottom level multiplies two three-bit numbers on a six-bit bus. -/
def bottom (a b : Word) : Word × Nat :=
  let z := schoolbook 6 (resize 6 a) (resize 6 b)
  (z.1, z.2 + 320)

theorem bottom_spec {a b : Word} {x y : Nat} (hx : Holds a 3 x) (hy : Holds b 3 y) :
    Holds (bottom a b).1 6 (x*y) ∧ (bottom a b).2 ≤ 1040 := by
  obtain ⟨he,hc⟩ := schoolbook_contract 6 (by decide) x y
  simp only [bottom, resize_eq, hx.value, hy.value, he, ← Int.natCast_mul]
  exact ⟨holds_encode (product_lt hx hy), Nat.add_le_add_right hc 320⟩

end HookLean.BinaryWord.Karatsuba
