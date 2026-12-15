import HookMathlib.ArrayDefs
import HookMathlib.ArrayLabels
import HookMathlib.ArrayBits
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Reading the paired equations as plane sums

The even-numbered Lean row of each pair is its total equation and the next
row is its cap equation. The numbering of the planes in the paper starts
at one, so its even planes have Boolean label `true`.
-/

noncomputable section
namespace HookLean.Young.Arrays
open Paired

variable {d e f j : ℕ}

abbrev Raw (d e f j : ℕ) := Binary.Values (@column d e f) j

def entry (x : Raw d e f j) (p : Cell d e f) : ℕ := (x (.inl p)).val
def slackValue (x : Raw d e f j) (r : Fin (d+e+f)) : ℕ := (x (.inr r)).val

def plane (X : Cell d e f → ℕ) (r : Fin (d+e+f)) (s : Bool) : ℕ :=
  ∑ p, if touches r s p then X p else 0

theorem sum_cell (X : Cell d e f → ℕ) :
    (∑ p, X p) = ∑ i, ∑ k, ∑ l, X (i,k,l) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

theorem planeA (X : Cell d e f → ℕ) (i : Fin d) (s : Bool) :
    plane X (posA e f i) s = ∑ k, ∑ l, X ((i,s),k,l) := by
  rw [plane, sum_cell]
  simp only [touchesA, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']

theorem planeB (X : Cell d e f → ℕ) (k : Fin e) (s : Bool) :
    plane X (posB d f k) s = ∑ i, ∑ l, X (i,(k,s),l) := by
  rw [plane, sum_cell]
  simp only [touchesB, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq']

theorem planeC (X : Cell d e f → ℕ) (l : Fin f) (s : Bool) :
    plane X (posC d e l) s = ∑ i, ∑ k, X (i,k,(l,s)) := by
  rw [plane, sum_cell]
  simp only [touchesC, Fintype.sum_ite_eq']

private theorem times_bit (n : ℕ) (b : Bool) : n * b.toNat = if b then n else 0 := by
  cases b <;> simp

theorem total_eq (x : Raw d e f j) (r : Fin (d+e+f)) :
    Binary.total column x (totalRow r) = plane (entry x) r false + plane (entry x) r true := by
  simp only [Binary.total, Fintype.sum_sum_type, slack_total, cell_total, mul_add, mul_zero,
    Finset.sum_const_zero, add_zero, Finset.sum_add_distrib, plane, entry, times_bit]

theorem cap_eq (x : Raw d e f j) (r : Fin (d+e+f)) :
    Binary.total column x (capRow r) = plane (entry x) r true + slackValue x r := by
  simp only [Binary.total, Fintype.sum_sum_type, slack_cap, cell_cap, times_bit, beq_iff_eq,
    Fintype.sum_ite_eq', plane, entry, slackValue]

variable {a b c : Axis}

abbrev Values (a b c : Axis) (j : ℕ) := Raw a.length b.length c.length j

def Valid (a b c : Axis) {j : ℕ} (x : Values a b c j) : Prop :=
  Binary.total column x = rhs a b c

/-- Both equations, including the slack, for each diagonal box. -/
theorem valid_iff (x : Values a b c j) :
    Valid a b c x ↔ ∀ r,
      plane (entry x) r false + plane (entry x) r true =
        (coords a b c r).1 + (coords a b c r).2 + 1 ∧
      plane (entry x) r true + slackValue x r = (coords a b c r).2 := by
  rw [Valid, funext_iff, all_rows]
  simp only [total_eq, cap_eq, rhs_total, rhs_cap]

theorem slack_unique {x : Values a b c j} (h : Valid a b c x)
    (r : Fin (a.length+b.length+c.length)) :
    slackValue x r = (coords a b c r).2 - plane (entry x) r true := by
  have := ((valid_iff x).mp h r).2
  omega

/-- Two valid column choices with the same cells coincide on every slack too. -/
theorem valid_ext {x y : Values a b c j} (hx : Valid a b c x) (hy : Valid a b c y)
    (h : entry x = entry y) : x = y := by
  funext v
  apply Fin.ext
  cases v with
  | inl p => exact congrFun h p
  | inr r =>
    change slackValue x r = slackValue y r
    rw [slack_unique hx, slack_unique hy, h]

theorem marked_le (x : Raw d e f (j+1)) (p : Cell d e f)
    (h : marked (p.1.2,p.2.1.2,p.2.2.2) = true) : entry x p ≤ 1 := by
  have hm := (x (.inl p)).isLt
  change entry x p < 2 ^ Binary.width (j+1) (column (.inl p)) at hm
  simp [Binary.width, column, cell, h] at hm
  omega

theorem entry_le_plane (X : Cell d e f → ℕ) (p : Cell d e f) :
    X p ≤ plane X (posA e f p.1.1) p.1.2 := by
  let r := posA e f p.1.1
  have hp : touches r p.1.2 p = true := (touchesA _ _ _).mpr rfl
  unfold plane
  convert Finset.single_le_sum (f := fun q => if touches r p.1.2 q then X q else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p) using 1
  simp [hp]

/-- The bound used in the finite array representation is automatic. -/
theorem entry_le {n : ℕ} (ha : size a = n) (hb : size b = n) (hc : size c = n)
    {x : Values a b c j} (hx : Valid a b c x) (p : Cell a.length b.length c.length) :
    entry x p ≤ n := by
  let r := posA b.length c.length p.1.1
  have hr := rhs_le a b c n ha hb hc (totalRow r)
  rw [← show Binary.total column x = rhs a b c from hx, total_eq] at hr
  refine (entry_le_plane _ p).trans (LE.le.trans ?_ hr)
  cases p.1.2
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

/-! ### Recovering the unique choice of the even margins -/

def PairOK (pq : ℕ × ℕ) (P : Bool → ℕ) : Prop :=
  P false + P true = pq.1 + pq.2 + 1 ∧ P true ≤ pq.2

def Fits (a : Axis) (P : Fin a.length → Bool → ℕ) : Prop :=
  ∀ i, PairOK (a.get i) (P i)

def Balanced (a b c : Axis) (X : Cell a.length b.length c.length → ℕ) : Prop :=
  ∀ r, PairOK (coords a b c r) (plane X r)

theorem balanced_iff (X : Cell a.length b.length c.length → ℕ) :
    Balanced a b c X ↔
      Fits a (fun i => plane X (posA _ _ i)) ∧
      Fits b (fun i => plane X (posB _ _ i)) ∧
      Fits c (fun i => plane X (posC _ _ i)) := by
  rw [Balanced, all_positions]
  simp only [coordsA, coordsB, coordsC, Fits]

theorem valid_balanced {x : Values a b c j} (hx : Valid a b c x) :
    Balanced a b c (entry x) := by
  intro r
  obtain ⟨ht,hc⟩ := (valid_iff x).mp hx r
  exact ⟨ht, Nat.le.intro hc⟩

variable {P : Fin a.length → Bool → ℕ}

def recover (h : Fits a P) : Choice a :=
  fun i => ⟨P i true, Nat.lt_succ_of_le (h i).2⟩

theorem recovered_margin (h : Fits a P) (i : Fin a.length) (s : Bool) :
    P i s = margin a (recover h) (i,s) := by
  cases s
  · have := (h i).1
    simp only [margin, recover, Bool.false_eq_true, ↓reduceIte]
    omega
  · rfl

theorem fits_of_margin (k : Choice a) (h : ∀ i s, P i s = margin a k (i,s)) :
    Fits a P := by
  intro i
  have hk := (k i).isLt
  simp only [PairOK, h, margin, Bool.false_eq_true, ↓reduceIte]
  omega

end HookLean.Young.Arrays
