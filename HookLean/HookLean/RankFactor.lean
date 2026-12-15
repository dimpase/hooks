import HookLean.FastBits

/-!
# Uniformity of the rank factors

The exponent constant in each bound is independent of the input size
and rank. Prove closure under addition and multiplication so that the
polynomial factors from addressing and setup need no implicit constants.
-/

namespace HookLean.BitModel
open TreeWork

/-- A bound of the form `2^(A k b(k))` for a constant `A`. -/
def RankBound (f : Nat → Nat) : Prop :=
  ∃ A : Nat, ∀ k : Nat, 0 < k → f k ≤ 2^(A*(k*bits k))

namespace RankBound
variable {f g : Nat → Nat}

theorem const (n : Nat) : RankBound (fun _ => n) := by
  refine ⟨bits n, fun k hk => Nat.le_trans (Dense.log_capacity n) ?_⟩
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.mul_pos hk (Nat.succ_pos _)))

theorem self : RankBound (fun k => k) := by
  refine ⟨1, fun k hk => Nat.le_trans (Dense.log_capacity k) ?_⟩
  rw [Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ hk)

theorem add (hf : RankBound f) (hg : RankBound g) : RankBound (fun k => f k + g k) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B+1, fun k hk => ?_⟩
  have h₁ := Nat.le_trans (hA k hk) (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (Nat.le_add_right A B)))
  have h₂ := Nat.le_trans (hB k hk) (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right _ (Nat.le_add_left B A)))
  apply Nat.le_trans (Nat.add_le_add h₁ h₂)
  rw [← Nat.mul_two, ← Nat.pow_succ, Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_pos hk (Nat.succ_pos _)) _)

theorem mul (hf : RankBound f) (hg : RankBound g) : RankBound (fun k => f k * g k) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B, fun k hk => ?_⟩
  rw [Nat.add_mul, Nat.pow_add]
  exact Nat.mul_le_mul (hA k hk) (hB k hk)

theorem pow (n : Nat) (hf : RankBound f) : RankBound (fun k => (f k)^n) := by
  obtain ⟨A,hA⟩ := hf
  refine ⟨n*A, fun k hk => ?_⟩
  rw [Nat.mul_assoc n, Nat.mul_comm n, Nat.pow_mul]
  exact Nat.pow_le_pow_left (hA k hk) _

theorem log (hf : RankBound f) : RankBound (fun k => bits (f k)) := by
  obtain ⟨A,hA⟩ := hf.add (const 1)
  exact ⟨A,fun k hk => Nat.le_trans (Nat.add_le_add_right (Nat.log2_le_self (f k)) 1) (hA k hk)⟩

theorem perms : RankBound (fun k => k^(3*k)) := by
  refine ⟨3, fun k _ => ?_⟩
  apply Nat.le_trans (Nat.pow_le_pow_left (Dense.log_capacity k) (3*k))
  rw [← Nat.pow_mul, Nat.mul_comm _ (3*k), Nat.mul_assoc]
  exact Nat.le_refl _

theorem states (a b : Nat) : RankBound (fun k => 2^(a*k + bits k*(b*k))) := by
  refine ⟨a+b, fun k _ => ?_⟩
  dsimp only
  rw [Nat.add_mul, ← Nat.mul_assoc a, ← Nat.mul_assoc b, Nat.mul_comm (bits k)]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _)

theorem capacity : RankBound (fun k => 2^addressBits k) := by
  simpa only [addressBits, Nat.pow_succ] using (states 24 15).mul (const 2)

end RankBound

/-- Build polynomial bounds from the closure lemmas without expanding powers. -/
local macro "rank_bound" : tactic =>
  `(tactic| with_reducible repeat' first
    | exact RankBound.self
    | assumption
    | exact RankBound.capacity
    | exact RankBound.const _
    | exact RankBound.perms
    | exact RankBound.states _ _
    | apply RankBound.log
    | apply RankBound.add
    | apply RankBound.mul
    | apply RankBound.pow)

theorem base_rank : RankBound base := by
  unfold base localBase addressBits OutputBound.rate
  rank_bound

theorem leafBase_rank : RankBound leafBase := by
  unfold leafBase
  apply RankBound.add base_rank
  unfold Index.scanRate Index.passCost Index.stride
  have ha : RankBound addressBits := by
    unfold addressBits
    rank_bound
  rank_bound

theorem setup_rank : RankBound setupFactor := by
  unfold setupFactor PlanWork.budget PlanWork.axisCost PlanWork.maxCompile
  apply RankBound.mul _ base_rank
  rank_bound

theorem single_rank : RankBound singleFactor := by
  unfold singleFactor Dense.rankFactor
  apply RankBound.add setup_rank
  apply RankBound.mul _ base_rank
  apply RankBound.mul (RankBound.states 24 15)
  rank_bound

theorem list_rank : RankBound listFactor := by
  unfold listFactor Dense.rankFactor
  apply RankBound.add setup_rank
  apply RankBound.mul _ base_rank
  apply RankBound.add (RankBound.const 1)
  apply RankBound.mul (RankBound.states 24 15)
  rank_bound

theorem fast_rank (C : Nat) : RankBound (fastFactor C) := by
  unfold fastFactor
  apply RankBound.add setup_rank
  apply RankBound.mul (RankBound.states 72 39)
  unfold treeFactor
  dsimp only
  have hb := base_rank
  have hl := leafBase_rank
  rank_bound

/-- One constant works for all three algorithms simultaneously. -/
theorem uniform_rank (C : Nat) : ∃ A : Nat, ∀ k : Nat, 0 < k →
    singleFactor k ≤ 2^(A*(k*bits k)) ∧ listFactor k ≤ 2^(A*(k*bits k)) ∧
    fastFactor C k ≤ 2^(A*(k*bits k)) := by
  obtain ⟨A,hA⟩ := (single_rank.add list_rank).add (fast_rank C)
  refine ⟨A, fun k hk => ?_⟩
  have h := hA k hk
  dsimp only at h
  omega

end HookLean.BitModel
