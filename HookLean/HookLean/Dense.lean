import HookLean.DenseCounts

/-!
# Uniform operation bounds for the stored algorithms

With every listed operation priced at most `C`, the direct algorithm costs
a rank-dependent factor times the number of digits times `C`. For all hooks
the same type of bound uses the number of outputs in place of the number
of digits. The operation classes are specified in `DensePrices`. This
theorem concerns evaluation on the given plan and system descriptions.
-/

namespace HookLean.Dense
open Paired

variable (p : Prices)

/-- A common upper rate for the charged operations. -/
def Prices.Bounded (C : Nat) : Prop :=
  p.read ≤ C ∧ p.write ≤ C ∧ p.state ≤ C ∧ p.guard ≤ C ∧ p.add ≤ C ∧ p.sub ≤ C ∧
  p.pick ≤ C ∧ p.filter ≤ C ∧ p.node ≤ C ∧ p.sign ≤ C ∧ p.phase ≤ C ∧ p.emit ≤ C

/-- One digit of a single term, with room for the fixed overhead. -/
def Prices.singleUnit (k : Nat) : Nat :=
  p.slot + p.perParent k + p.read + p.termExtra

/-- One output of the shared tree, including two parents per output. -/
def Prices.rowUnit (k : Nat) : Nat :=
  p.slot + 2*p.perParent k + (p.read+p.emit) + (p.phase+p.sign+p.emit) +
    (p.sign+p.add+p.emit)

theorem Prices.single_le (k n : Nat) : p.single k n ≤ (n.log2+1)*p.singleUnit k := by
  have hp : 0 < n.log2+1 := by omega
  have h1 := Nat.le_mul_of_pos_left p.slot hp
  have h2 := Nat.le_mul_of_pos_left p.read hp
  have h3 := Nat.le_mul_of_pos_left p.termExtra hp
  rw [single, singleUnit, Nat.mul_add (n.log2+1), Nat.mul_add (n.log2+1),
    Nat.mul_add (n.log2+1)]
  omega

theorem Prices.row_le (k n : Nat) (hn : n ≠ 0) :
    p.row k n ≤ n*p.rowUnit k := by
  have h0 := Nat.le_mul_of_pos_left p.slot (Nat.pos_of_ne_zero hn)
  have h : 2^(n.log2+1)-1 ≤ n*2 := by
    have := Nat.log2_self_le hn
    rw [Nat.pow_succ]
    omega
  have hp := Nat.mul_le_mul_right (p.perParent k) h
  rw [Nat.mul_assoc] at hp
  rw [row, hookRow, rowUnit, Nat.mul_add n (p.slot + 2*p.perParent k +
    (p.read+p.emit) + (p.phase+p.sign+p.emit)), Nat.mul_add n (p.slot + 2*p.perParent k +
    (p.read+p.emit)), Nat.mul_add n (p.slot + 2*p.perParent k), Nat.mul_add n p.slot]
  omega

variable (C : Nat)

theorem Prices.slot_uniform (hp : p.Bounded C) : p.slot ≤ 8*C := by
  unfold slot
  obtain ⟨_,_,_,_,_,_,_,_⟩ := hp
  omega

theorem Prices.parent_uniform (hp : p.Bounded C) (N : Nat) :
    p.parent N ≤ (9*N+25)*C := by
  have h := p.slot_uniform C hp
  obtain ⟨_,_,_,_,_,_,_,hf,hn,_⟩ := hp
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left (N+3) h)
    (Nat.mul_le_mul_left N hf)) hn) ?_
  rw [Nat.add_mul N, Nat.mul_left_comm N, Nat.add_mul (9*N), Nat.mul_assoc 9 N C]
  omega

theorem Prices.singleUnit_uniform (hp : p.Bounded C) (k : Nat) :
    p.singleUnit k ≤ (9*(8*k^3+3*k)+39)*C := by
  have hs := p.slot_uniform C hp
  have ht := p.parent_uniform C hp (8*k^3+3*k)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := hp
  rw [singleUnit, perParent, termExtra, Nat.add_mul _ 39 C]
  rw [Nat.add_mul _ 25 C] at ht
  omega

theorem Prices.rowUnit_uniform (hp : p.Bounded C) (k : Nat) :
    p.rowUnit k ≤ (18*(8*k^3+3*k)+66)*C := by
  have hs := p.slot_uniform C hp
  have ht := p.parent_uniform C hp (8*k^3+3*k)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_⟩ := hp
  rw [rowUnit, perParent, Nat.add_mul _ 66 C, Nat.mul_assoc 18]
  rw [Nat.add_mul _ 25 C, Nat.mul_assoc 9] at ht
  omega

theorem meterSignedFormula_uniform (hp : p.Bounded C) (k : Nat) (hk : 0 < k)
    (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (meterSignedFormula p k a b c n).2 ≤
      rankFactor k * (9*(8*k^3+3*k)+39) * (n.log2+1) * C := by
  refine Nat.le_trans (meterSignedFormula_le p k hk a b c hd he hf n) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (p.single_le k n)
    (Nat.mul_le_mul_left _ (p.singleUnit_uniform C hp k)))) ?_
  exact Nat.le_of_eq (by ac_rfl)

theorem meterAllHooks_uniform (hp : p.Bounded C) (k : Nat) (hk : 0 < k)
    (a b : Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) (hn : n ≠ 0) :
    (meterAllHooks p k a b n).2 ≤ (1 + rankFactor k * (18*(8*k^3+3*k)+66)) * n * C := by
  refine Nat.le_trans (meterAllHooks_le p k hk a b hd he n) ?_
  have hr := Nat.le_trans (p.row_le k n hn) (Nat.mul_le_mul_left _ (p.rowUnit_uniform C hp k))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hemit⟩ := hp
  rw [Nat.add_mul 1, Nat.add_mul, Nat.one_mul]
  refine Nat.add_le_add (Nat.mul_le_mul_left n hemit) ?_
  refine Nat.le_trans (Nat.mul_le_mul_left (rankFactor k) hr) ?_
  exact Nat.le_of_eq (by ac_rfl)

end HookLean.Dense
