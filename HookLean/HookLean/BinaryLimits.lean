import HookLean.BinaryInterface
import HookLean.ClassBound

/-!
# Input sizes, signed widths and output charges

Each coordinate in a Frobenius axis has its own end marker. We count
these markers on input so that even an empty tape occupies space. On
output we count only the bits of the answers. Delimiters and traversal
are already included in the formatter's price.
-/

namespace HookLean.Binary
open Packed.Bits TreeWork

/-- Digits and two coordinate end markers per diagonal box. -/
def inputSize (xs : Axis) := (xs.map fun p => p.1.length + p.2.length + 2).sum

private theorem size_lt {xs : Axis} {a : Paired.Axis} (h : Input.Represents xs a) :
    Paired.size a < 2^inputSize xs := by
  induction h with
  | nil => decide
  | @cons p q x y ps as' hp hq _ ih =>
    let W := p.length+q.length+inputSize ps
    have h₁ : x < 2^W := hp.value ▸ Nat.lt_of_lt_of_le (Input.decode_bound p)
      (Nat.pow_le_pow_right (by decide) (by unfold W; omega))
    have h₂ : y < 2^W := hq.value ▸ Nat.lt_of_lt_of_le (Input.decode_bound q)
      (Nat.pow_le_pow_right (by decide) (by unfold W; omega))
    have h₃ : Paired.size as' < 2^W := Nat.lt_of_lt_of_le ih
      (Nat.pow_le_pow_right (by decide) (by unfold W; omega))
    change x+y+1+Paired.size as' < 2^(p.length+q.length+2+inputSize ps)
    rw [Nat.add_right_comm _ 2 (inputSize ps), Nat.pow_add _ _ 2]
    change _ < 2^W * 4
    omega

theorem input_le {xs : Axis} {a : Paired.Axis} (h : Input.Represents xs a)
    {n : Nat} (ha : Paired.size a ≤ n) :
    inputSize xs ≤ 4*a.length*bits n := by
  induction h with
  | nil => simp [inputSize]
  | @cons p q x y ps as' hp hq _ ih =>
    change x+y+1+Paired.size as' ≤ n at ha
    have hx := Nat.le_trans hp.length_le (Input.bits_mono (by omega : x ≤ n))
    have hy := Nat.le_trans hq.length_le (Input.bits_mono (by omega : y ≤ n))
    have hs := ih (by omega)
    have ht : 0 < bits n := Nat.succ_pos _
    change p.length+q.length+2+inputSize ps ≤ 4*(as'.length+1)*bits n
    rw [Nat.mul_succ, Nat.add_mul]
    omega

theorem input_ge {xs : Axis} {a : Paired.Axis} (h : Input.Represents xs a)
    {n : Nat} (ha : Paired.size a = n) (hn : 0 < n) :
    bits n ≤ inputSize xs := by
  have hs := size_lt h
  rw [ha] at hs
  exact (Nat.log2_lt (Nat.ne_of_gt hn)).mpr hs

theorem width_cubic {k : Nat} (hk : 0 < k) (n : Nat) :
    OutputBound.width k n ≤ 19*k^3*bits n := by
  apply Nat.mul_le_mul_right
  have h₁ : k ≤ k^3 := by simpa using Nat.pow_le_pow_right hk (by decide : 1 ≤ 3)
  have h₂ : k^2 ≤ k^3 := Nat.pow_le_pow_right hk (by decide)
  have h₃ := Nat.mul_le_mul_right (3*k) (show bits k ≤ 2*k by
    unfold bits
    have := Nat.log2_le_self k
    omega)
  rw [Nat.mul_mul_mul_comm, ← Nat.pow_two] at h₃
  unfold OutputBound.rate
  omega

def outputSize (vs : List Tape) := (vs.map List.length).sum

theorem digits_length (n : Nat) : (digits n).length = bits n := encode_length ..

theorem digits_decode (n : Nat) : Input.decode (digits n) = n := Input.decode_bits n

theorem magnitude_le (n : Nat) : ClassBound.bits n ≤ (digits n).length := by
  rw [digits_length, ClassBound.bits]
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem format_le (w : BinaryWord.Word) :
    (Output.format w).1.length ≤ (Output.format w).2 := by
  rw [Output.format_value, Output.format_charge, encode_length]
  by_cases he : Input.decode w = 0
  · rw [he, show bits 0 = 1 from rfl]; omega
  have h : bits (Input.decode w) ≤ w.length :=
    (Nat.log2_lt he).mpr (Input.decode_bound _)
  omega

theorem formatList_le (ws : List BinaryWord.Word) :
    outputSize (Output.formatList ws).1 ≤ (Output.formatList ws).2 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have h := format_le w
    change (Output.format w).1.length + outputSize (Output.formatList ws).1 ≤
      (Output.format w).2 + (Output.formatList ws).2 + 4
    omega

/-- Every returned bit is charged at least once, on all inputs. -/
theorem output_le (xs ys : Axis) :
    outputSize (hooks xs ys).1 ≤ (hooks xs ys).2 :=
  Nat.le_trans (formatList_le _) (Nat.le_add_left _ _)

end HookLean.Binary
