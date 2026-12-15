import HookLean.KaratsubaRec

/-!
# Karatsuba multiplication on arbitrary signed words

Pad to a supported width, multiply two unsigned inputs and return
the low half of the ordinary product. The same word operation serves
all signed integers, including negative inputs and truncated products.
-/

namespace HookLean.BinaryWord
open TreeWork

namespace Karatsuba

/-- Start at depth b(s). The outer allowance covers computing the
width from the length, making clocks for the two input pads and the
output, the three copying scans and the top-level control. -/
def full : Multiplier := fun s a b =>
  let d := bits s
  let t := width d
  let z := multiply d (resize t a) (resize t b)
  (resize (2*s) z.1, z.2 + 128*t)

theorem full_contract : UnsignedContract full (fun s => 4096*3^bits s) := by
  intro s _ a b ha hb
  have hx : Holds a s (Input.decode a) := ⟨ha,rfl⟩
  have hy : Holds b s (Input.decode b) := ⟨hb,rfl⟩
  have hw : s ≤ width (bits s) :=
    Nat.le_trans (Nat.le_of_lt (Input.lt_capacity s)) (Nat.le_add_right _ _)
  obtain ⟨he,hc⟩ := multiply_spec (bits s) (hx.resize _ hw) (hy.resize _ hw)
  have hl := holds_encode (product_lt hx hy)
  dsimp only [full]
  rw [resize_eq, he.value]
  exact ⟨hl.length, hl.value, by have := width_le (bits s); omega⟩

end Karatsuba

def karatsuba : Multiplier := lowHalf Karatsuba.full

theorem karatsuba_contract :
    Contract karatsuba (fun s => 4100 * 3^bits s) := by
  intro s hs x y
  obtain ⟨he,hc⟩ := lowHalf_contract Karatsuba.full_contract s hs x y
  have h : s ≤ 3^bits s :=
    Nat.le_trans (Nat.le_of_lt (Input.lt_capacity s)) (Nat.pow_le_pow_left (by decide) _)
  exact ⟨he, Nat.le_trans hc (by dsimp only; omega)⟩

end HookLean.BinaryWord
