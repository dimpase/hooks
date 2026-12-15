import HookLean.PackedBitCosts
import HookLean.PackedBitHooks
import HookLean.PackedBitSingle

/-!
# Direct and simultaneous scans with binary target preparation

Both programs include the charges for enumeration, column compilation
and target preparation. The hook algorithm uses the binary input size
as one extra tape and reads the two child bits directly.
-/

namespace HookLean.BitModel

open Packed TreeWork

def singleBinary (k : Nat) (a b c : Bits.Axis) (n : Nat) : Int × Nat :=
  Bits.single (uniform (word k n)) k n (word k n) a b c

theorem singleBinary_refines (k : Nat) (a b c : Paired.Axis) (n : Nat) :
    let x := singleBinary k (Bits.encodeAxis (bits n) a)
      (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n
    let y := single k a b c n
    x.1 = y.1 ∧ x.2 ≤ y.2 :=
  Bits.single_refines (uniform (word k n)) k n _ a b c (word_ge_stream k n)

def hooksBinary (k : Nat) (a b : Bits.Axis) (n : Nat) : List Int × Nat :=
  Bits.hooks (uniform (word k n)) k n (word k n) (Bits.encode (bits n) n) a b

theorem hooksBinary_refines (k : Nat) (a b : Paired.Axis) (n : Nat) :
    let x := hooksBinary k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b) n
    let y := hooks k a b n
    x.1 = y.1 ∧ x.2 ≤ y.2 :=
  Bits.hooks_refines (uniform (word k n)) k n _ a b (word_ge_stream k n)

end HookLean.BitModel
