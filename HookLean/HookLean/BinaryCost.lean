import HookLean.PackedBitCosts
import HookLean.PackedTree
import HookLean.RankFactor

/-!
# The fast algorithm from binary inputs and a priced multiplier

Inside a node the local precision depends on the number of leaves
in its two children. The list address width is global. The bound
with the maximum of these widths pays for both without another
logarithmic factor. Only the scalar multiplication is a parameter.
-/

namespace HookLean.BitModel
open TreeWork BinaryWord Packed Paired

def packedFast (f : Multiplier) (k : Nat) (hk : 0 < k) (a b c : Bits.Axis) (n : Nat) :=
  fastBinary (product f (leafWord k n)) k hk a b c n

theorem packedFast_refines {f : Multiplier} {price : Nat → Nat} (hf : Contract f price)
    (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    let x := packedFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n
    let y := fast (tariff price (leafWord k n)) k hk a b c n
    x.1 = y.1 ∧ x.2 ≤ y.2 :=
  fastBinary_refines _ _ k hk a b c n (product_refines hf _ _ fun _ => Nat.le_add_right _ _)

/-- Each matrix is built by a single scan per column. Both the output
value and this identity are independent of the chosen price bound. -/
theorem packedFast_result {f : Multiplier} {price : Nat → Nat} (hf : Contract f price)
    (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (packedFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).1 =
      sumPlans a b c (fun x y z => StateBound.matrixTerm k hk x y z n) :=
  (packedFast_refines hf k hk a b c n).1.trans (fast_result ..)

def binaryRate (C k : Nat) := C + (11 + leafBase k) + leafBase k

theorem binary_tariff (C k n : Nat) :
    FastAt (tariff (fun s => C*s*bits s) (leafWord k n)) (binaryRate C k) (bits n) := by
  intro s _
  let B := max (bits s) (bits (bits n))
  have h₁ : C*s*bits s ≤ C*s*B := Nat.mul_le_mul_left _ (Nat.le_max_left ..)
  have h₂ : leafWord k n * s ≤ leafBase k * s * B := by
    rw [leafWord,Nat.mul_right_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_max_right ..)
  have h₃ : 11*s ≤ 11*s*B := Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le
    (Nat.succ_pos _) (Nat.le_max_left _ _))
  unfold tariff binaryRate
  simp only [Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add h₁ (Nat.add_le_add h₃ h₂)) h₂

def binaryFactor (C k : Nat) := fastFactor (binaryRate C k) k

theorem packedFast_le {f : Multiplier} {C : Nat} (hf : FastMultiplier f C)
    (k : Nat) (hk : 0 < k) (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k)
    (h₃ : c.length ≤ k) (n : Nat) :
    (packedFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).2 ≤ binaryFactor C k * treeLength n :=
  Nat.le_trans (packedFast_refines hf k hk a b c n).2
    (fast_le_at _ _ k hk a b c hd he h₃ n (binary_tariff C k n))

theorem binary_rank (C : Nat) : RankBound (binaryFactor C) := by
  unfold binaryFactor fastFactor
  apply RankBound.add setup_rank
  apply RankBound.mul (RankBound.states 72 39)
  unfold treeFactor
  dsimp only
  unfold binaryRate
  with_reducible repeat' first
    | exact base_rank
    | exact leafBase_rank
    | exact RankBound.self
    | exact RankBound.const _
    | apply RankBound.log
    | apply RankBound.add
    | apply RankBound.mul
    | apply RankBound.pow

end HookLean.BitModel
