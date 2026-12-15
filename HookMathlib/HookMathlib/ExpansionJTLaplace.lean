import HookLean.JacobiTrudi
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Correctness of the integer Laplace expansion

A subproblem has the remaining rows of the partition, an offset for the first
row, the remaining original column numbers, and a remaining degree. Every term
of its determinant has the same total index, namely the sum of the shifted rows
and the columns. If this sum is negative then each term contains an entry with
negative index. This accounts for the algorithm's pruning when the next index
exceeds the remaining degree.
-/

namespace HookLean.JT

variable {d : ℕ} {R : Type*} [CommRing R]

/-- Scaling the complete symmetric functions by factorials gives the
integer recurrence used by `JT.entries`. -/
theorem H_eq_of_recurrence (x : Point) (h : ℕ → R) (h0 : h 0 = 1)
    (hsucc : ∀ r : ℕ, ((r+1 : ℕ) : R) * h (r+1) =
      ∑ j ∈ Finset.range (r+1),
        h j * (((r+1-j : ℕ) : R) * (x.getD (r-j) 0 : R))) (m : ℕ) :
    (H x m : R) = (fact m : R) * h m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    cases m with
    | zero => simp [H_zero, h0, fact]
    | succ r =>
      rw [H_succ, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum,
        fact, Nat.cast_mul, mul_comm _ (fact r : R), mul_assoc, hsucc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have hr : (ratio r j : R) * fact j = fact r := by
        rw [← Nat.cast_mul, ratio_exact (Nat.le_of_lt_succ hj')]
      simp only [Nat.cast_mul, ih j hj']
      rw [← hr]
      simp only [mul_comm, mul_left_comm, mul_assoc]

private theorem zipIdx_ofFn (c : Fin d → ℕ) :
    (List.ofFn c).zipIdx = List.ofFn (fun k => (c k, k.val)) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp

private theorem eraseIdx_ofFn (c : Fin (d+1) → ℕ) (k : Fin (d+1)) :
    (List.ofFn c).eraseIdx k.val = List.ofFn (fun j => c (k.succAbove j)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, k.isLt]
  · intro i h h'
    rw [List.getElem_eraseIdx h, List.getElem_ofFn h']
    split
    · next hi =>
      rw [List.getElem_ofFn, Fin.succAbove_of_castSucc_lt _ _ (by exact hi)]
      rfl
    · next hi =>
      rw [List.getElem_ofFn, Fin.succAbove_of_le_castSucc _ _ (by exact le_of_not_gt hi)]
      rfl

private theorem cast_sign (k : ℕ) (a : ℤ) :
    ((if k % 2 = 0 then a else -a : ℤ) : R) = (-1 : R) ^ k * a := by
  by_cases hk : k % 2 = 0
  · simp [hk, (Nat.even_iff.mpr hk).neg_one_pow]
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    simp [hk, hodd.neg_one_pow]

private theorem laplace_cons (hs : List ℕ) (l : ℕ) (ls : List ℕ) (i : ℕ)
    (c : Fin (d+1) → ℕ) (s : ℕ) :
    (laplace hs (l :: ls) i (List.ofFn c) s : R) =
      ∑ k : Fin (d+1), if i ≤ l + c k ∧ l + c k - i ≤ s then
        (-1 : R) ^ k.val * ((choose s (l + c k - i) : R) * (hs.getD (l + c k - i) 0 : R) *
          (laplace hs ls (i+1) (List.ofFn fun j => c (k.succAbove j)) (s - (l + c k - i)) : R))
        else 0 := by
  rw [laplace, zipIdx_ofFn, List.map_ofFn, List.sum_ofFn, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, eraseIdx_ofFn]
  split
  · rw [cast_sign, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  · rw [Int.cast_zero]

/-- The row part of an index, with the index of the first remaining row
given by `i`. -/
def shifted (a : Fin d → ℕ) (i : ℕ) (r : Fin d) : ℤ :=
  (a r : ℤ) - ((i + r.val : ℕ) : ℤ)

private theorem shifted_tail (a : Fin (d+1) → ℕ) (i : ℕ) (r : Fin d) :
    shifted a i r.succ = shifted (fun j => a j.succ) (i+1) r := by
  unfold shifted
  rw [Fin.val_succ, Nat.add_succ, Nat.succ_add]

private theorem shifted_zero (a : Fin (d+1) → ℕ) (i : ℕ) :
    shifted a i 0 = (a 0 : ℤ) - i := by simp [shifted]

private theorem det_zero (h : ℤ → R) (hneg : ∀ j < 0, h j = 0)
    (a c : Fin d → ℕ) (i : ℕ)
    (hdeg : (∑ r, shifted a i r) + (∑ j, (c j : ℤ)) < 0) :
    (Matrix.of fun r j => h (shifted a i r + c j)).det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hsome : ∃ j, shifted a i (σ j) + c j < 0 := by
    by_contra! hn
    have hnonneg := Finset.sum_nonneg (s := Finset.univ) fun j _ => hn j
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (shifted a i)] at hnonneg
    exact hdeg.not_ge hnonneg
  obtain ⟨j, hj⟩ := hsome
  simp only [Matrix.of_apply]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (hneg _ hj), mul_zero]

/-- The integer evaluator computes the scaled determinant when the input
entries are `H_j = j! h_j`. Zero is required at every negative index. -/
theorem laplace_eq_det (x : Point) (h : ℤ → R) (hneg : ∀ j < 0, h j = 0)
    (hH : ∀ j : ℕ, (H x j : R) = (fact j : R) * h j)
    {n : ℕ} (a c : Fin d → ℕ) (i s : ℕ) (hs : s ≤ n)
    (hdeg : (∑ r, shifted a i r) + (∑ j, (c j : ℤ)) = s) :
    (laplace (entries x n) (List.ofFn a) i (List.ofFn c) s : R) =
      (fact s : R) * (Matrix.of fun r j => h (shifted a i r + c j)).det := by
  induction d generalizing i s with
  | zero =>
    simp at hdeg
    have hs0 : s = 0 := by omega
    subst s
    simp [laplace, fact]
  | succ d ih =>
    rw [List.ofFn_succ (f := a), laplace_cons, Matrix.det_succ_row_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.submatrix, Matrix.of_apply, shifted_tail, shifted_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succAbove (fun j => (c j : ℤ)) k,
      shifted_zero] at hdeg
    simp_rw [shifted_tail] at hdeg
    by_cases hp : i ≤ a 0 + c k
    · have hd : (a 0 : ℤ) - i + c k = ((a 0 + c k - i : ℕ) : ℤ) := by omega
      by_cases hle : a 0 + c k - i ≤ s
      · rw [ite_eq_left ⟨hp, hle⟩, hd, lookup_H x (hle.trans hs), hH,
          ih (fun r => a r.succ) (fun j => c (k.succAbove j)) (i+1)
            (s - (a 0 + c k - i)) (by omega) (by omega)]
        have hchoose : (choose s (a 0 + c k - i) : R) *
            ((fact (a 0 + c k - i) : R) * fact (s - (a 0 + c k - i))) = fact s := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, choose_exact hle]
        rw [← hchoose]
        ac_rfl
      · rw [ite_eq_right (by omega), det_zero h hneg (fun r => a r.succ)
          (fun j => c (k.succAbove j)) (i+1) (by omega), mul_zero, mul_zero]
    · rw [ite_eq_right (by omega), hneg _ (by omega), mul_zero, zero_mul, mul_zero]

end HookLean.JT
