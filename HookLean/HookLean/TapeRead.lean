import HookLean.SystemArithmetic

/-!
# Sequential access to matrix entries

A list represents consecutive fixed-width records. Starting at its
first record, decrement the binary address once per record. A borrow
identifies the requested record. The price allows for a return pass,
so successive requests may restart at the beginning. The same operation
works on a list of columns and on a column of words.
-/

namespace HookLean.BitModel.Index
open TreeWork

variable {α : Type} {W i s q : Nat}

/-- One subtractor digit per address bit. An initial borrow subtracts
one even from an empty counter, where the only possible address is zero. -/
theorem countdown (hi : i < 2^W) :
    (minus W i 0 true).1.2 = decide (i = 0) ∧
    (0 < i → (minus W i 0 true).1.1 = i-1) := by
  have h := minus_spec hi (Nat.two_pow_pos W) true
  dsimp only at h
  cases hb : (minus W i 0 true).1.2 <;> rw [hb] at h <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one] at h
  · rw [decide_eq_false (by omega)]
    exact ⟨rfl, by omega⟩
  · rw [decide_eq_true (by omega)]
    exact ⟨rfl, by omega⟩

/-- The argument `r` is the bit width of a record. Charge the ripple
decrement, four traversals of each record for movement and copying,
and control including the end test. The default also pays for a copy. -/
def seek (W r : Nat) (d : α) : Nat → List α → α × Nat
  | _, [] => (d, stride W r)
  | i, x::xs =>
    let u := minus W i 0 true
    let v := if u.1.2 then (x,0) else seek W r d u.1.1 xs
    (v.1,v.2 + (u.2 + 4*r + 7))

theorem seek_spec (r : Nat) (d : α) (xs : List α) (hi : i < 2^W) :
    (seek W r d i xs).1 = xs[i]?.getD d ∧
    (seek W r d i xs).2 ≤ (i+1)*stride W r := by
  induction xs generalizing i with
  | nil => exact ⟨by simp [seek], Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
  | cons x xs ih =>
    obtain ⟨hc,hb⟩ := countdown hi
    have h : (minus W i 0 true).2 + 4*r + 7 = stride W r := by
      rw [minus_cost, stride]
      omega
    cases i with
    | zero => simp [seek, h, hc]
    | succ i =>
      obtain ⟨he,hp⟩ := ih (Nat.lt_trans (Nat.lt_succ_self i) hi)
      simp only [seek, hc, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        hb (Nat.succ_pos i), Nat.add_sub_cancel, he, h, List.getElem?_cons_succ, true_and]
      rw [Nat.succ_mul (i+1)]
      exact Nat.add_le_add_right hp _

/-- A scan can address up to `2^W` records. Each record may contain
up to that many words of width `s`. Either `W` or `W+1` counter bits
are allowed, since the length itself could be exactly `2^W`. -/
theorem seek_le {u r : Nat} (d : α) (xs : List α) (hi : i < 2^u)
    (hw : u ≤ W+1) (hj : i < 2^W) (hr : r ≤ 2^W*s) :
    (seek u r d i xs).2 ≤ passCost W * (s+1) := by
  apply Nat.le_trans (seek_spec r d xs hi).2
  rw [passCost, Nat.mul_assoc]
  apply Nat.mul_le_mul hj
  have h : stride u r ≤ stride (W+1) (2^W*s) := by unfold stride; omega
  apply Nat.le_trans h
  rw [stride, stride, Nat.mul_succ _ s, Nat.add_mul, Nat.add_mul, Nat.mul_assoc 4]
  omega

theorem word_seek_le {r : Nat} (d : α) (xs : List α) (hi : i < 2^W) :
    (seek W r d i xs).2 ≤ scanRate W * (r+1) := by
  have h := seek_le (s := r) d xs hi (Nat.le_succ W) hi
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)))

theorem length_width (hq : q ≤ 2^W) : bits q ≤ W+1 :=
  Nat.le_of_succ_le_succ (Dense.bits_le (x := q) hq)

theorem index_width (i : Fin q) : i.val < 2^bits q :=
  Nat.lt_of_lt_of_le i.isLt (Dense.log_capacity q)

end HookLean.BitModel.Index
