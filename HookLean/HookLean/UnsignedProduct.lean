import HookLean.BinaryMultiply
import HookLean.Output

/-!
# From unsigned multiplication to products of signed words

A multiplier may return the entire ordinary product of its two
unsigned inputs. No hypotheses about signs, truncation or overflow
are needed. The fixed-width shift-and-add identity lets us compare
the low bits of two products directly, including for negative inputs.
-/

namespace HookLean.BinaryWord
open TreeWork

/-- Reading any word as unsigned and writing it back preserves its bits. -/
theorem unsigned_cycle (w : Word) : encode w.length (Input.decode w) = w := by
  rw [Output.encode_nat, Input.encode_decode]

theorem unsigned_encode (s : Nat) (x : Int) :
    encode s (Input.decode (encode s x)) = encode s x := by
  simpa using unsigned_cycle (encode s x)

/-- The low product bits do not depend on how either input's high bit
is interpreted. Compute the same shift-and-add expression in two ways. -/
theorem unsigned_low (s : Nat) (x y : Int) :
    encode s (↑(Input.decode (encode s x) * Input.decode (encode s y) : Nat)) =
      encode s (x*y) := by
  rw [Int.natCast_mul]
  have h := (shiftAdd_spec (Input.decode (encode s x)) (Input.decode (encode s y))
    s s (Nat.le_refl _)).1
  simp only [unsigned_encode] at h
  exact h.symm.trans (shiftAdd_spec x y s s (Nat.le_refl _)).1

/-- Reading enough low bits of an ordinary product gives the answer on
the signed bus, without testing the signs or performing a correction. -/
theorem unsigned_prefix {s : Nat} {w : Word} {x y : Int} (hw : s ≤ w.length)
    (h : Input.decode w = Input.decode (encode s x) * Input.decode (encode s y)) :
    w.take s = encode s (x*y) := by
  have he := congrArg (List.take s) (unsigned_cycle w)
  rw [take_encode _ _ _ hw, h, unsigned_low] at he
  exact he.symm

/-- A full unsigned product on two equally padded input words. -/
def UnsignedContract (f : Multiplier) (price : Nat → Nat) : Prop :=
  ∀ s : Nat, 0 < s → ∀ a b : Word, a.length = s → b.length = s →
    let z := f s a b
    z.1.length = 2*s ∧ Input.decode z.1 = Input.decode a * Input.decode b ∧ z.2 ≤ price s

/-- Project the unsigned product to the low half, charging for the
read, write and head movements of a sequential copy. -/
def lowHalf (f : Multiplier) : Multiplier := fun s a b =>
  let z := f s a b
  (z.1.take s, z.2 + 4*s)

theorem lowHalf_contract {f : Multiplier} {price : Nat → Nat} (h : UnsignedContract f price) :
    Contract (lowHalf f) (fun s => price s + 4*s) := by
  intro s hs x y
  obtain ⟨hl,hv,hc⟩ := h s hs _ _ (length_encode s x) (length_encode s y)
  exact ⟨unsigned_prefix (by omega) hv, Nat.add_le_add_right hc _⟩

theorem lowHalf_fast {f : Multiplier} {C : Nat}
    (h : UnsignedContract f (fun s => C*s*bits s)) :
    FastMultiplier (lowHalf f) (C+4) := by
  intro s hs x y
  obtain ⟨he,hc⟩ := lowHalf_contract h s hs x y
  refine ⟨he,Nat.le_trans hc ?_⟩
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _

end HookLean.BinaryWord
