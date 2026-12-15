import HookMathlib.AppendixCubicDefs
import HookMathlib.AppendixHooks

/-!
# Hook products of three rows with a column tail

After removing the first column, only three rows remain, possibly
including zero rows. Their beta numbers are `x+1`, `y`, and `z-1`.
The three pairwise differences supply the numerator in Appendix A.2.
-/

namespace HookLean.Appendix
open YoungDiagram Finset

private theorem beta_three (D : YoungDiagram) (h : D.colLen 0 ≤ 3) (a b c : ℕ)
    (ha : D.betaNumber 3 0 = a) (hb : D.betaNumber 3 1 = b) (hc : D.betaNumber 3 2 = c) :
    hooks D * ((a-b)*(a-c)*(b-c)) = a.factorial * b.factorial * c.factorial := by
  have hd := D.prod_hookLength_mul_prod_betaNumber_sub_eq_prod_factorial h
  have hprod (f : ℕ → ℕ) : ∏ i ∈ range 3, f i = f 0 * f 1 * f 2 := by
    rw [prod_range_succ, prod_range_succ, prod_range_succ, prod_range_zero, one_mul]
  rw [hprod, hprod (fun i => (D.betaNumber 3 i).factorial)] at hd
  simpa only [show Ico 1 3 = ({1,2} : Finset ℕ) by decide,
    show Ico 2 3 = ({2} : Finset ℕ) by decide, show Ico 3 3 = (∅ : Finset ℕ) by decide,
    show 0+1 = 1 by rfl, show 1+1 = 2 by rfl, show 2+1 = 3 by rfl,
    prod_insert (show 1 ∉ ({2} : Finset ℕ) by decide), prod_singleton, prod_empty, mul_one,
    ha, hb, hc, hooks] using hd

/-- Remove the first column of a diagram. -/
private def cut (D : YoungDiagram) := (D.transpose.dropRows 1).transpose

private theorem rowLen_cut (D : YoungDiagram) (i : ℕ) :
    (cut D).rowLen i = D.rowLen i - 1 := by
  rw [cut, rowLen_transpose, colLen_dropRows, colLen_transpose]

private theorem split_col (D : YoungDiagram) :
    hooks D = (∏ i ∈ range (D.colLen 0), D.hookLength (i,0)) * hooks (cut D) := by
  conv_lhs => rw [← hooks_transpose, hooks_split]
  simp only [rowLen_transpose, hookLength_transpose, Prod.swap_prod_mk, cut, hooks_transpose]

variable (x y z l : ℕ) (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 < z)

private theorem hooks_cut_three :
    hooks (cut (three x y z l hxy hyz hz)) * ((x-y+1)*(x-z+2)*(y-z+1)) =
      (x+1).factorial * y.factorial * (z-1).factorial := by
  let D := cut (three x y z l hxy hyz hz)
  have h : D.colLen 0 ≤ 3 := by
    rw [← rowLen_eq_zero_iff, rowLen_cut, rowLen_three]
    simp
    split <;> rfl
  have h₀ : D.betaNumber 3 0 = x+1 := by
    rw [betaNumber, rowLen_cut, rowLen_three]
    simp only [↓reduceIte]
    omega
  have h₁ : D.betaNumber 3 1 = y := by
    rw [betaNumber, rowLen_cut, rowLen_three]
    simp only [↓reduceIte, one_ne_zero]
    omega
  have h₂ : D.betaNumber 3 2 = z-1 := by
    rw [betaNumber, rowLen_cut, rowLen_three]
    rfl
  simpa only [show x+1-y = x-y+1 by omega, show x+1-(z-1) = x-z+2 by omega,
    show y-(z-1) = y-z+1 by omega] using beta_three D h _ _ _ h₀ h₁ h₂

private theorem col_three :
    (∏ i ∈ range ((three x y z l hxy hyz hz).colLen 0),
      (three x y z l hxy hyz hz).hookLength (i,0)) =
      (x+l+2)*(y+l+1)*(z+l)*l.factorial := by
  let D := three x y z l hxy hyz hz
  have h (i) (hi : i < l+3) : D.hookLength (i,0) = D.rowLen i + (l+2-i) := by
    have hp : 0 < D.rowLen i := rowLen_pos_iff.mpr (by rw [height_three]; exact hi)
    simp only [hookLength_def, armLength_def, legLength_def, D, height_three]
    unfold D at *
    omega
  rw [height_three, Nat.add_comm l, prod_range_add, prod_range_succ, prod_range_succ,
    prod_range_succ, prod_range_zero, one_mul, h 0 (by omega), h 1 (by omega), h 2 (by omega)]
  have h₀ : D.rowLen 0 = x := (rowLen_three x y z l hxy hyz hz 0).trans (by rfl)
  have h₁ : D.rowLen 1 = y := (rowLen_three x y z l hxy hyz hz 1).trans (by rfl)
  have h₂ : D.rowLen 2 = z := (rowLen_three x y z l hxy hyz hz 2).trans (by rfl)
  rw [h₀,h₁,h₂]
  have hp : ∏ i ∈ range l, D.hookLength (3+i,0) = l.factorial := by
    rw [← Nat.descFactorial_self l, Nat.descFactorial_eq_prod_range]
    refine prod_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [h (3+i) (by omega), rowLen_three]
    split_ifs <;> omega
  rw [hp]
  rfl

/-- The hook-length identity for a shape `(x,y,z,1ˡ)`, with denominators cleared. -/
theorem three_degree {n : ℕ} (ρ : Nat.Partition n)
    (hρ : ofPartition ρ = three x y z l hxy hyz hz) :
    degree ρ * (x.factorial * y.factorial * z.factorial * l.factorial) *
      ((x+1)*(x+l+2)*(y+l+1)*(z+l)) =
    n.factorial * (z*(x-y+1)*(x-z+2)*(y-z+1)) := by
  have hh : hooks (ofPartition ρ) * ((x-y+1)*(x-z+2)*(y-z+1)) =
      (x+l+2)*(y+l+1)*(z+l)*l.factorial * ((x+1).factorial*y.factorial*(z-1).factorial) := by
    rw [hρ, split_col, col_three, mul_assoc, hooks_cut_three]
  have hf : z.factorial = z * (z-1).factorial := by
    exact (by simpa only [Nat.sub_add_cancel hz] using Nat.factorial_succ (z-1))
  calc
    _ = degree ρ * z * ((x+l+2)*(y+l+1)*(z+l)*l.factorial *
        ((x+1).factorial*y.factorial*(z-1).factorial)) := by
      rw [hf, Nat.factorial_succ x]
      ac_rfl
    _ = degree ρ * hooks (ofPartition ρ) * (z*(x-y+1)*(x-z+2)*(y-z+1)) := by
      rw [← hh]
      ac_rfl
    _ = _ := by rw [degree_mul_hooks]

end HookLean.Appendix
