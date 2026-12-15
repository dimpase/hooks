import HookLean.BitModel

/-!
# The fast method in the binary cost model

At the leaves the charge depends on the bit length of the digit index.
At internal nodes it depends on the total width of each child product.
The final sum uses the full result width. These distinct prices avoid
charging a full-length integer operation for each input digit.
-/

namespace HookLean.BitModel
open Dense Paired TreeWork

/-- The input-length factor `L (floor (log₂ L) + 1)²`. -/
def treeLength (n : Nat) := bits n * (bits (bits n))^2

theorem bits_le_treeLength (n : Nat) : bits n ≤ treeLength n :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

def treeFactor (C k : Nat) :=
  let N := 8*k^3+3*k
  (8+(9*N+25))*leafBase k + (C+base k)*(N+2)*(bits (N+2)+1) + 6*base k

def fastFactor (C k : Nat) :=
  setupFactor k + 2^(72*k + bits k*(39*k)) * treeFactor C k

theorem leaf_bound (k n N : Nat) :
    ((uniform (leafWord k n)).slot + (uniform (leafWord k n)).parent N)*bits n ≤
      (8+(9*N+25))*leafBase k * treeLength n := by
  have hs := Prices.slot_uniform _ _ (uniform_bound (leafWord k n))
  have hp := Prices.parent_uniform _ _ (uniform_bound (leafWord k n)) N
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add hs hp))
  rw [← Nat.add_mul, leafWord, ← Nat.mul_assoc, Nat.mul_right_comm, treeLength, ← Nat.mul_assoc,
    Nat.pow_two]
  exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem final_bound (k n : Nat) :
    Packed.finishCost (uniform (word k n)) ≤ 6 * base k * treeLength n := by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ (bits_le_treeLength n))
  rw [Nat.mul_assoc]
  change word k n + word k n + word k n + word k n + word k n + word k n ≤ 6 * word k n
  omega

theorem tree_bound (C k n : Nat) :
    Packed.perPlan (uniform (leafWord k n)) (uniform (word k n))
      (C+base k) (8*k^3+3*k) (bits n) ≤ treeFactor C k * treeLength n := by
  unfold treeFactor
  dsimp only
  rw [Nat.add_mul, Nat.add_mul, Packed.perPlan]
  apply Nat.add_le_add _ (final_bound k n)
  apply Nat.add_le_add (leaf_bound k n _)
  rw [scalarFactor, treeLength, Nat.mul_assoc _ (bits n)]
  exact Nat.le_refl _

/-- The measured stored algorithm, including the one-time setup charge. -/
def fast (mulPrice : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Int × Nat :=
  let v := Packed.solve (uniform (leafWord k n)) (uniform (word k n))
    (internal mulPrice k) k hk a b c n
  (v.1, PlanWork.setup a b c * word k n + v.2)

theorem fast_result (mulPrice : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (fast mulPrice k hk a b c n).1 =
      sumPlans a b c (fun x y z => StateBound.matrixTerm k hk x y z n) :=
  Packed.solve_result ..

theorem internal_fast_at {mulPrice : Nat → Nat} {C L : Nat} (h : FastAt mulPrice C L)
    (k : Nat) : FastAt (internal mulPrice k) (C + base k) L := by
  intro s hs
  rw [internal, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (h s hs) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

theorem fast_le_at (mulPrice : Nat → Nat) (C : Nat) (k : Nat) (hk : 0 < k)
    (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat)
    (hp : FastAt mulPrice C (bits n)) :
    (fast mulPrice k hk a b c n).2 ≤ fastFactor C k * treeLength n := by
  rw [fast, fastFactor, Nat.add_mul, Nat.mul_assoc _ (treeFactor C k)]
  exact Nat.add_le_add (Nat.le_trans (setup_le k hk a b c hd he hf n)
      (Nat.mul_le_mul_left _ (bits_le_treeLength n)))
    (Nat.le_trans (Packed.solve_le_at _ _ _ k hk _ a b c n (internal_fast_at hp k) hd he hf)
      (Nat.mul_le_mul_left _ (tree_bound C k n)))

theorem fast_le (mulPrice : Nat → Nat) (C : Nat) (hp : Fast mulPrice C) (k : Nat) (hk : 0 < k)
    (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (fast mulPrice k hk a b c n).2 ≤ fastFactor C k * treeLength n :=
  fast_le_at mulPrice C k hk a b c hd he hf n (hp.atLength _)

end HookLean.BitModel
