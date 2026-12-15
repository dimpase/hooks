import HookLean.DensePaired
import HookLean.TreeWork

/-!
# The final signed accumulators

A carry table for one permutation triple has at most one contribution per
bit assignment. Summing any sublist of plans costs at most the additional
bits of the number of plans. The same estimate holds for every entry of
a partially accumulated hook list, including all the intermediate values of
the right fold used by the stored algorithm.
-/

namespace HookLean.OutputBound

open Paired TreeWork

/-- The digit-independent factor in the signed output width. -/
def rate (k : Nat) := 8*k^3 + 3*k + bits k * (3*k)

/-- Allocation in bits, including a sign and at least one magnitude bit. -/
def width (k n : Nat) := precision (rate k) (bits n)

private theorem abs_sum {α : Type} {xs : List α} {f : α → Int} {B : Nat}
    (h : ∀ x ∈ xs, (f x).natAbs ≤ B) : (xs.map f).sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem sum_width {k n : Nat} (hk : 0 < k) {α : Type} {ps : List α} {f : α → Int}
    (hlen : ps.length ≤ k^(3*k))
    (h : ∀ p ∈ ps, (f p).natAbs ≤ 2^((8*k^3+3*k)*bits n)) :
    bits (ps.map f).sum.natAbs + 1 ≤ width k n := by
  have hpow : k ≤ 2^(bits k) :=
    Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hk)).mp (Nat.lt_succ_self _))
  apply signed_width (Nat.succ_pos _)
  apply Nat.le_trans (abs_sum h)
  have hplans := Nat.le_trans hlen (Nat.pow_le_pow_left hpow (3*k))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hplans)
  rw [← Nat.pow_mul, ← Nat.pow_add, rate, Nat.add_mul (8*k^3+3*k), Nat.add_comm]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n.log2)) _)

theorem contribution_bound (a b c : Axis) (n : Nat) {k : Nat}
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    (contribution a b c n).natAbs ≤ 2^((8*k^3+3*k)*bits n) := by
  rw [contribution, phase, ← Dense.withSign_eq]
  have h := Carry.count_bound (system a.length b.length c.length) (rhs a b c) (bits n) Carry.zero
  have h' := Nat.le_trans h (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (StateBound.column_count _ _ _ k hd he hf)))
  unfold Dense.withSign
  split
  · exact h'
  · rwa [Int.natAbs_neg]

/-- Any subset of the enumerated terms, preserving multiplicities. -/
theorem single_width {k : Nat} (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat)
    {ps : List Dense.PlanTriple} (hs : ps.Sublist (pairs (plans a) (pairs (plans b) (plans c)))) :
    bits (ps.map (Dense.signedTerm k n)).sum.natAbs + 1 ≤ width k n := by
  apply sum_width hk
  · apply Nat.le_trans hs.length_le
    rw [triple_count]
    exact StateBound.factorial_bound _ _ _ k hk hd he hf
  intro p hp
  obtain ⟨hx,hyz⟩ := Dense.mem_pairs (hs.subset hp)
  obtain ⟨hy,hz⟩ := Dense.mem_pairs hyz
  have h₁ := Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hx)) hd
  have h₂ := Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hy)) he
  have h₃ := Nat.le_trans (Nat.le_of_eq (StateBound.plan_rank hz)) hf
  rw [Dense.signedTerm, Dense.contribution_correct k hk _ _ _ h₁ h₂ h₃]
  unfold Dense.withSign
  split <;> simpa only [Int.natAbs_neg] using contribution_bound _ _ _ n h₁ h₂ h₃

theorem signedFormula_width {k : Nat} (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    bits (Dense.signedFormula k a b c n).natAbs + 1 ≤ width k n :=
  single_width hk a b c hd he hf n (List.Sublist.refl _)

/-- Uniform width throughout the simultaneous accumulation of all hooks. -/
theorem batch_width {k : Nat} (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n)
    {ps : List PlanPair} (hs : ps.Sublist (pairs (plans a) (plans b))) :
    ∀ x ∈ Dense.batch k ps n, bits x.natAbs + 1 ≤ width k n := by
  have rank (p : PlanPair) (hp : p ∈ ps) : p.1.2.length ≤ k ∧ p.2.2.length ≤ k := by
    obtain ⟨hx,hy⟩ := Dense.mem_pairs (hs.subset hp)
    rw [StateBound.plan_rank hx, StateBound.plan_rank hy]
    exact ⟨hd,he⟩
  have sizes (p : PlanPair) (hp : p ∈ ps) : size p.1.2 = n ∧ size p.2.2 = n := by
    obtain ⟨hx,hy⟩ := Dense.mem_pairs (hs.subset hp)
    exact ⟨(plan_size hx).trans ha, (plan_size hy).trans hb⟩
  rw [Dense.batch_correct k hk ps rank, batch_correct ps n hn sizes]
  intro x hx
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  apply sum_width hk
  · apply Nat.le_trans hs.length_le
    rw [pairs_length, plans_length, plans_length]
    simpa only [show fact 1 = 1 from rfl, Nat.mul_one] using
      StateBound.factorial_bound _ _ 1 k hk hd he hk
  intro p hp
  obtain ⟨h₁,h₂⟩ := rank p hp
  rw [Paired.term, ← Dense.withSign_eq]
  have h := contribution_bound _ _ (hook n t) n h₁ h₂ hk
  unfold Dense.withSign
  split <;> simpa only [Int.natAbs_neg] using h

/-- Total space in bits for writing the complete list of signed answers. -/
def outputSize (xs : List Int) := (xs.map fun x => bits x.natAbs + 1).sum

theorem outputSize_le {xs : List Int} {B : Nat}
    (h : ∀ x ∈ xs, bits x.natAbs + 1 ≤ B) : outputSize xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [outputSize]
  | cons x xs ih =>
    rw [outputSize, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm (xs.length * B)]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem output_width {k : Nat} (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n) :
    outputSize (Dense.allHooks k a b n) ≤ n * width k n := by
  have h := outputSize_le (batch_width hk a b hd he n hn ha hb (List.Sublist.refl _))
  change outputSize (Dense.allHooks k a b n) ≤ (Dense.allHooks k a b n).length * _ at h
  have hl : (Dense.allHooks k a b n).length = n := by
    rw [Dense.allHooks_correct k hk _ _ hd he, allHooks_correct a b n hn ha hb,
      List.length_map, List.length_range]
  rwa [hl] at h

end HookLean.OutputBound
