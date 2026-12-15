import HookLean.PackedBitSetup
import HookLean.TreeWork

/-!
# Hook targets from the binary size parameter

The binary predecessor of the size supplies the arm of the initial
hook. The opposite leg tape is zero. The costs of the borrow scan,
zero filling and the branch at zero are included in the setup bound.
-/

namespace HookLean.Packed.Bits

open TreeWork

/-- Propagate a borrow through the initial zeros. A visit checks the
tape end, reads the bit, tests the borrow and writes the result bit. -/
def borrow : Tape → Tape × Nat
  | [] => ([],1)
  | true::xs => (false::xs,4)
  | false::xs =>
    let b := borrow xs
    (true::b.1,b.2+4)

theorem borrow_charge (s : Tape) : (borrow s).2 ≤ 4*s.length + 1 := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases x <;> simp only [borrow, List.length_cons] <;> omega

theorem borrow_eq (L n : Nat) (hn : 0 < n) :
    (borrow (encode L n)).1 = encode L (n-1) := by
  induction L generalizing n with
  | zero => rfl
  | succ L ih =>
    by_cases h : n%2 = 1
    · have h₁ : (n-1)%2 ≠ 1 := by omega
      have h₂ : (n-1)/2 = n/2 := by omega
      simp [encode, Nat.testBit_zero, h, h₁, h₂, borrow]
    · have h₁ : (n-1)%2 = 1 := by omega
      have h₂ : (n-1)/2 = n/2-1 := by omega
      simp [encode, Nat.testBit_zero, h, h₁, h₂, borrow, ih (n/2) (by omega)]

theorem zero_tape (L : Nat) : List.replicate L false = encode L 0 := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [List.replicate_succ, ih, encode]
    rfl

/-- Produce the initial hook from the padded size tape. At size zero
the natural-number specification uses a truncated predecessor. -/
def initialHook (n : Nat) (s : Tape) : Axis × Nat :=
  let x := if n = 0 then (s,1) else borrow s
  ([(x.1,List.replicate s.length false)], x.2 + 4*s.length + 2)

theorem initialHook_eq (n : Nat) :
    (initialHook n (encode (bits n) n)).1 = encodeAxis (bits n) (Paired.hook n 0) := by
  by_cases hn : n = 0
  · subst n; rfl
  · simp only [initialHook, ite_eq_right hn, borrow_eq _ _ (by omega : 0 < n),
      encode_length, zero_tape]
    rfl

theorem initialHook_cost (n : Nat) :
    (initialHook n (encode (bits n) n)).2 ≤ 8*bits n+3 := by
  have h := borrow_charge (encode (bits n) n)
  rw [encode_length] at h
  simp only [initialHook, encode_length]
  split <;> omega

/-- Reserve enough of the target preparation allowance for generating
the initial hook. Each permutation pair can pay for its own copy. -/
theorem pair_charge_le (n w : Nat) (hw : 32 * bits n ≤ w) (a b : Paired.Axis) :
    termSetup (bits n) w a b (Paired.hook n 0) +
      (initialHook n (encode (bits n) n)).2 ≤
      PlanWork.compileCost a.length b.length 1 * w := by
  let s := a.length+b.length+1
  have hp : 0 < bits n := Nat.succ_pos _
  have hs : s ≤ s*s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hcap : 9*s+(s+1) ≤ 2*s*(2*s+3)+1 := by
    rw [Nat.mul_add (2*s) (2*s) 3, Nat.mul_assoc 2 s (2*s), Nat.mul_left_comm s 2 s]
    omega
  have hsum : s*(14*bits n + 12) + 2 + w/2 + (initialHook n (encode (bits n) n)).2 ≤
      (s+1)*w := by
    have h := initialHook_cost n
    rw [Nat.succ_mul s w, Nat.add_assoc, Nat.add_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
  rw [termSetup, setupCharge, prepare_charge, Nat.add_assoc]
  apply Nat.le_trans (Nat.add_le_add_left hsum _)
  rw [← Nat.add_mul, Nat.add_assoc]
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (PlanWork.compileCost_le _ _ _)
  rw [Nat.add_assoc _ (2*s*(2*s+3)) 1]
  exact Nat.add_le_add_left hcap _

def pairSetup (n w : Nat) (s : Paired.PlanPair) :=
  termSetup (bits n) w s.1.2 s.2.2 (Paired.hook n 0) +
    (initialHook n (encode (bits n) n)).2

theorem doubles_setup_le (n w : Nat) (hw : 32*bits n ≤ w) (a b : Paired.Axis) :
    (PlanWork.doubles a b).2*w +
        ((Paired.pairs (Paired.plans a) (Paired.plans b)).map (pairSetup n w)).sum ≤
      PlanWork.hookSetup a b * w := by
  rw [PlanWork.hookSetup, PlanWork.doubles_result, Nat.add_mul, Nat.mul_assoc]
  apply Nat.add_le_add_left
  apply Dense.sum_map_le
  intro s hs
  obtain ⟨hx,hy⟩ := Dense.mem_pairs hs
  have h := pair_charge_le n w hw s.1.2 s.2.2
  change pairSetup n w s ≤ _ at h
  rwa [StateBound.plan_rank hx, StateBound.plan_rank hy] at h

end HookLean.Packed.Bits
