import HookMathlib.FlowUpper

/-!
# Independent integer parameters for balanced flows

In a bipartition with `r+1` vertices on each side, give an independent
parameter to every crossing arc with nonzero target index. An extra
`r*T` on each arc from a root to a nonroot makes the remaining outflow
at each nonroot nonnegative. After that, fill the two arcs between roots
to equalize the crossing totals. All the parameters can be read back.
-/

noncomputable section
namespace HookLean.Young.Flow

variable {r T : ℕ}

/-- Independent entries for the box used in the lower bound. -/
abbrev Parameters (r T : ℕ) := Side (r+1) × Fin r → Fin (T+1)

namespace Parameters

variable (z : Parameters r T)

/-- Arcs with nonroot targets. -/
def given (b : Bool) (i : Fin (r+1)) (j : Fin r) : ℕ :=
  (if i = 0 then r*T else 0) + (z ((b,i),j)).val

def incoming (b : Bool) (j : Fin r) := ∑ i, given z b i j
def outgoing (b : Bool) (i : Fin (r+1)) := ∑ j, given z b i j

theorem incoming_ge (b : Bool) (j : Fin r) : r*T ≤ incoming z b j := by
  rw [incoming, Fin.sum_univ_succ]
  simp only [given, ↓reduceIte]
  omega

theorem incoming_le (b : Bool) (j : Fin r) : incoming z b j ≤ 2*(r+1)*T := by
  have ht : ∑ i : Fin (r+1), (z ((b,i),j)).val ≤ (r+1)*T := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin (r+1) => T)
      (f := fun i => (z ((b,i),j)).val) (fun _ _ => Nat.le_of_lt_succ (Fin.isLt _)))
  simp only [incoming, given, Finset.sum_add_distrib, Fintype.sum_ite_eq', Nat.mul_assoc]
  rw [Nat.succ_mul r T] at *
  omega

theorem outgoing_le (b : Bool) (i : Fin r) : outgoing z b i.succ ≤ r*T := by
  simp only [outgoing, given, Fin.succ_ne_zero, ↓reduceIte, zero_add]
  simpa using (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin r => T)
    (f := fun j => (z ((b,i.succ),j)).val) (fun _ _ => Nat.le_of_lt_succ (Fin.isLt _)))

/-- Remaining outflow of the vertex of index `i+1`, sent to the opposite root. -/
def rim (b : Bool) (i : Fin r) := incoming z (!b) i - outgoing z b i.succ

theorem rim_add (b : Bool) (i : Fin r) :
    rim z b i + outgoing z b i.succ = incoming z (!b) i :=
  Nat.sub_add_cancel ((outgoing_le z b i).trans (incoming_ge z (!b) i))

def used (b : Bool) := (∑ i, rim z b i) + ∑ j, incoming z b j

theorem used_le (b : Bool) : used z b ≤ 4*(r+1)^2*T := by
  have ht : ∑ _ : Fin r, 2*(r+1)*T = r * (2*(r+1)*T) := by simp
  have h₁ : ∑ i, rim z b i ≤ r * (2*(r+1)*T) := by
    rw [← ht]
    exact Finset.sum_le_sum fun i _ =>
      (Nat.sub_le _ _).trans (incoming_le z (!b) i)
  have h₂ : ∑ j, incoming z b j ≤ r * (2*(r+1)*T) := by
    rw [← ht]
    exact Finset.sum_le_sum fun j _ => incoming_le z b j
  apply (Nat.add_le_add h₁ h₂).trans
  rw [← two_mul, Nat.mul_assoc 2 (r+1) T, mul_left_comm r 2, ← mul_assoc 2 2]
  calc
    _ ≤ 4 * ((r+1) * ((r+1) * T)) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ = _ := by rw [pow_two]; ac_rfl

/-- Complete the matrix from side `b` to the opposite side, with total `L`. -/
def cross (L : ℕ) (b : Bool) (i j : Fin (r+1)) : ℕ :=
  Fin.cases (Fin.cases (L-used z b) (rim z b) i) (given z b i) j

def row (L : ℕ) (b : Bool) (i : Fin (r+1)) := ∑ j, cross z L b i j
def col (L : ℕ) (b : Bool) (j : Fin (r+1)) := ∑ i, cross z L b i j

theorem col_succ (L : ℕ) (b : Bool) (j : Fin r) :
    col z L b j.succ = incoming z b j := by simp [col,cross,incoming]

theorem balance_succ (L : ℕ) (b : Bool) (i : Fin r) :
    row z L b i.succ = col z L (!b) i.succ := by
  rw [row, Fin.sum_univ_succ, col_succ]
  simp only [cross, Fin.cases_zero, Fin.cases_succ]
  exact rim_add z b i

variable {L : ℕ} (hL : 4*(r+1)^2*T ≤ L)
include hL

theorem col_total (b : Bool) : ∑ j, col z L b j = L := by
  rw [Fin.sum_univ_succ, col, Fin.sum_univ_succ]
  simp only [col_succ, cross, Fin.cases_zero, Fin.cases_succ, add_assoc]
  exact Nat.sub_add_cancel ((used_le z b).trans hL)

theorem row_total (b : Bool) : ∑ i, row z L b i = L := by
  unfold row
  rw [Finset.sum_comm]
  exact col_total z hL b

theorem balance (b : Bool) (i : Fin (r+1)) : row z L b i = col z L (!b) i := by
  cases i using Fin.cases with
  | succ i => exact balance_succ z L b i
  | zero =>
    have he := (row_total z hL b).trans (col_total z hL (!b)).symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (col z L (!b))] at he
    simpa only [balance_succ, add_left_inj] using he

end Parameters
end HookLean.Young.Flow
