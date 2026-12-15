import HookLean.BinaryInterface

/-!
# Direct bit bounds retaining the three actual ranks

Keep the number of permutations and the size of one temporary carry
box separate from the polynomial price. In a hook list the third rank
is one, including when the first two ranks are equal to one.
-/

namespace HookLean.BitModel
open Paired Dense TreeWork Packed

def boxSize (k d e f : Nat) := (2*(8*k^2))^(2*(d+e+f))

def boxPrice (k : Nat) := (PlanWork.budget k + (1 + (18*(8*k^3+3*k)+66))) * base k

def boxFactor (k d e f : Nat) := fact d * fact e * fact f * boxSize k d e f * boxPrice k

theorem boxSize_pos {k : Nat} (hk : 0 < k) (d e f : Nat) : 0 < boxSize k d e f :=
  Nat.pow_pos (Nat.mul_pos (by decide) (StateBound.width_pos hk))

private theorem total {P Q R k n X Y : Nat} (hp : 0 < P) (hq : 0 < Q) (hr : 0 < R)
    (hx : X ≤ P*PlanWork.budget k)
    (hy : Y ≤ R*word k n + P*Q*(R*((18*(8*k^3+3*k)+66)*word k n))) :
    X * word k n + Y ≤ P*Q*boxPrice k*(R*bits n) := by
  let F := 18*(8*k^3+3*k)+66
  have hx' := Nat.le_trans hx (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right P hq))
  have hs : X*word k n ≤ P*Q*(R*(PlanWork.budget k * word k n)) := by
    apply Nat.le_trans (Nat.mul_le_mul_right _ hx')
    rw [Nat.mul_assoc (P*Q)]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hr)
  apply Nat.le_trans (Nat.add_le_add hs (Nat.le_trans hy
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hq)) _)))
  rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
  rw [show word k n + F*word k n = (1+F)*word k n by rw [Nat.add_mul 1 F, Nat.one_mul],
    ← Nat.add_mul]
  unfold boxPrice word F
  exact Nat.le_of_eq (by ac_rfl)

variable {k : Nat} (hk : 0 < k) (a b c : Paired.Axis) (ha : a.length ≤ k)
  (hb : b.length ≤ k) (hc : c.length ≤ k) (n : Nat)

include hk ha hb hc in
theorem direct_box :
    (binarySingle k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).2 ≤
      boxFactor k a.length b.length c.length * (bits n)^2 := by
  apply Nat.le_trans (binarySingle_refines k hk a b c ha hb hc n).2
  rw [single, boxFactor, Nat.pow_two (bits n)]
  apply total (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _))
    (boxSize_pos hk _ _ _) (Nat.succ_pos _) (PlanWork.setup_plans a b c ha hb hc)
  apply Nat.le_trans (meterSignedFormula_boxes _ k hk a b c ha hb hc n)
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Prices.single_le _ k n)
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Prices.singleUnit_uniform _ _ (uniform_bound _) k)
  exact Nat.mul_le_mul_right _ (by omega)

include hk ha hb in
theorem hooks_box (hn : 0 < n) :
    (binaryHooks k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b) n).2 ≤
      boxFactor k a.length b.length 1 * (n * bits n) := by
  apply Nat.le_trans (binaryHooks_refines k hk a b ha hb n).2
  rw [hooks, boxFactor, show fact 1 = 1 from rfl, Nat.mul_one]
  apply total (Nat.mul_pos (fact_pos _) (fact_pos _)) (boxSize_pos hk _ _ _) hn
    (PlanWork.hookSetup_plans a b hk ha hb)
  apply Nat.le_trans (meterAllHooks_boxes _ k hk a b ha hb n)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  exact Nat.le_trans (Prices.row_le _ k n (Nat.ne_of_gt hn))
    (Nat.mul_le_mul_left _ (Prices.rowUnit_uniform _ _ (uniform_bound _) k))

end HookLean.BitModel
