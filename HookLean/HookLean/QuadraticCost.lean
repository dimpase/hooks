import HookLean.QuadraticTree
import HookLean.BinaryInterface

/-!
# Bit charges with a quadratic scalar multiplier

The bookkeeping includes the digit matrices, signed additions, data
movement, index operations, plan enumeration and final sum. Separate
the scalar product price from this overhead in the actual stored tree.
-/

namespace HookLean
open TreeWork Paired BinaryWord

namespace Packed
open Dense

private theorem split_sum {α : Type} (xs : List α) (f g p : α → Nat)
    (h : ∀ x, p x = f x + g x) :
    (xs.map p).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, h]
    omega

/-- Add a scalar price to a stored evaluation. Each leaf and each
term's outer sign and accumulation are charged only once. -/
theorem solve_add (p out : Prices) (f g price : Nat → Nat) (hp : ∀ s, price s = f s + g s)
    (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (solve p out price k hk a b c n).2 =
      (solve p out f k hk a b c n).2 + allWork g k hk a b c n := by
  simp only [solve, allWork, List.map_map, Function.comp_def]
  apply split_sum
  intro t
  simp only [signed, runTerm_eq]
  simp only [TreeWork.term, compute_add f g price hp]
  omega

end Packed

namespace BitModel

private theorem exp_ge_square (j : Nat) : (j+1)^2 ≤ 3*2^j := by
  match j with
  | 0 | 1 => decide
  | n+2 =>
    induction n with
    | zero => decide
    | succ m ih =>
      rw [Nat.pow_succ _ (m+2)]
      simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul,
        Nat.mul_one] at ih ⊢
      omega

theorem bits_square {s : Nat} (hs : 0 < s) : (bits s)^2 ≤ 3*s :=
  Nat.le_trans (exp_ge_square _) (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hs)))

theorem treeLength_square (n : Nat) : treeLength n ≤ 3*(bits n)^2 := by
  rw [treeLength, Nat.pow_two (bits n), ← Nat.mul_assoc, Nat.mul_comm 3 (bits n), Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (bits_square (Nat.succ_pos _))

theorem cost_split_at (p : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (fast (tariff p (leafWord k n)) k hk a b c n).2 =
      (fast (tariff (fun s => 0*s*bits s) (leafWord k n)) k hk a b c n).2 +
        allWork p k hk a b c n := by
  dsimp only [fast]
  rw [Nat.add_assoc]
  apply congrArg (Nat.add _)
  apply Packed.solve_add
  intro s
  simp only [internal, tariff, Nat.zero_mul]
  omega

theorem cost_split (C k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (fast (tariff (squarePrice C) (leafWord k n)) k hk a b c n).2 =
      (fast (tariff (fun s => 0*s*bits s) (leafWord k n)) k hk a b c n).2 +
        allWork (squarePrice C) k hk a b c n :=
  cost_split_at _ _ hk _ _ _ _

def quadraticFactor (C k : Nat) :=
  binaryFactor 0 k * 3 + 2^(72*k+bits k*(39*k)) * squareFactor C k

theorem quadratic_rank (C : Nat) : RankBound (quadraticFactor C) := by
  apply RankBound.add ((binary_rank 0).mul (RankBound.const 3))
  apply RankBound.mul (RankBound.states 72 39)
  unfold squareFactor
  with_reducible repeat' first
    | exact RankBound.self
    | exact RankBound.const _
    | apply RankBound.add
    | apply RankBound.mul
    | apply RankBound.pow

theorem quadratic_le {f : Multiplier} {C : Nat} (h : Contract f (squarePrice C))
    (k : Nat) (hk : 0 < k) (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k)
    (hf : c.length ≤ k) (n : Nat) :
    (binaryFast f k hk (Packed.Bits.encodeAxis (bits n) a) (Packed.Bits.encodeAxis (bits n) b)
      (Packed.Bits.encodeAxis (bits n) c) n).2 ≤ quadraticFactor C k * (bits n)^2 := by
  refine Nat.le_trans (binaryFast_refines h k hk a b c hd he hf n).2 ?_
  rw [cost_split, quadraticFactor, Nat.add_mul, Nat.mul_assoc (binaryFactor 0 k),
    Nat.mul_assoc (2^_)]
  exact Nat.add_le_add (Nat.le_trans (fast_le_at _ _ k hk a b c hd he hf n (binary_tariff 0 k n))
    (Nat.mul_le_mul_left _ (treeLength_square n))) (all_square C k hk a b c hd he hf n)

end BitModel
end HookLean
