import HookLean.KaratsubaTree
import HookLean.QuadraticCost

/-!
# Charging the stored tree with Karatsuba multiplication

The non-multiplication work is already bounded by a rank factor
times L b(L)^2. The geometric estimate below absorbs it into the
bound for the three-product recursion.
-/

namespace HookLean
open TreeWork Paired BinaryWord

namespace BitModel

private theorem geometric (d : Nat) : 2^d * d^2 ≤ 4*3^d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 => decide
  | n+5 =>
    induction n with
    | zero => decide
    | succ j ih =>
      have h : 2*(j+5+1)^2 ≤ 3*(j+5)^2 := by
        simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add]
        omega
      change 2^(j+5+1)*(j+5+1)^2 ≤ 4*3^(j+5+1)
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.pow_succ 3, ← Nat.mul_assoc 4]
      refine Nat.le_trans (Nat.mul_le_mul_left _ h) ?_
      rw [Nat.mul_comm 3, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ ih

theorem treeLength_kara (n : Nat) : treeLength n ≤ 4*kara (bits n) :=
  Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt (Input.lt_capacity (bits n)))) (geometric _)

def karatsubaFactor (C k : Nat) :=
  binaryFactor 0 k * 4 + 2^(72*k+bits k*(39*k)) * karaFactor C k

theorem karatsuba_rank (C : Nat) : RankBound (karatsubaFactor C) := by
  apply RankBound.add ((binary_rank 0).mul (RankBound.const 4))
  apply RankBound.mul (RankBound.states 72 39)
  unfold karaFactor
  with_reducible repeat' first
    | exact RankBound.self
    | exact RankBound.const _
    | apply RankBound.add
    | apply RankBound.mul
    | apply RankBound.pow

theorem karatsuba_le {f : Multiplier} {C : Nat} (h : Contract f (karaPrice C))
    (k : Nat) (hk : 0 < k) (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k)
    (hf : c.length ≤ k) (n : Nat) :
    (binaryFast f k hk (Packed.Bits.encodeAxis (bits n) a) (Packed.Bits.encodeAxis (bits n) b)
      (Packed.Bits.encodeAxis (bits n) c) n).2 ≤ karatsubaFactor C k * kara (bits n) := by
  refine Nat.le_trans (binaryFast_refines h k hk a b c hd he hf n).2 ?_
  rw [cost_split_at, karatsubaFactor, Nat.add_mul, Nat.mul_assoc (binaryFactor 0 k),
    Nat.mul_assoc (2^_)]
  exact Nat.add_le_add (Nat.le_trans (fast_le_at _ _ k hk a b c hd he hf n (binary_tariff 0 k n))
    (Nat.mul_le_mul_left _ (treeLength_kara n))) (all_kara C k hk a b c hd he hf n)

end BitModel
end HookLean
