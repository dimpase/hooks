import HookMathlib.RowDPRows
import HookMathlib.RowDPWitness
import HookMathlib.MatrixPolynomial

/-!
# Recovering the polynomial from the row states

Final column tests select the admissible matrices. The complete signed
sum agrees with the witness polynomial, without any restriction on the
coordinates. The formula for a subset of the column vectors also gives
a bound on intermediate sums.
-/

namespace HookLean.RowDP

open Hooks Polynomial
variable {d e n : ℕ}

abbrev Bounded (e n : ℕ) := Fin (2*e) → Fin (n+1)
abbrev PermPair (d e : ℕ) := Perm d × Perm e

def values (c : Bounded e n) : Sums e := fun j => (c j).val

def columnOK (v : Coordinates e) (τ : Perm e) (c : Bounded e n) : Prop :=
  mass (values c) = n ∧ Fits v τ (values c)

instance (v : Coordinates e) (τ : Perm e) (c : Bounded e n) :
    Decidable (columnOK v τ c) := by
  unfold columnOK
  infer_instance

def orientation (u : Coordinates d) (v : Coordinates e) (π : PermPair d e) : ℤ :=
  fixedSign u π.1 * fixedSign v π.2

theorem orientation_abs (u : Coordinates d) (v : Coordinates e) (π : PermPair d e) :
    (orientation u v π).natAbs = 1 := by
  simp [orientation, Int.natAbs_mul, fixedSign_abs]

noncomputable section
open scoped Classical

def encodeCols (M : BoundedTable d e n) : Bounded e n := fun j =>
  ⟨cols (entries M) j % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

private theorem encode_eq (M : BoundedTable d e n) (ht : total (entries M) = n) :
    values (encodeCols M) = cols (entries M) :=
  funext fun j => Nat.mod_eq_of_lt (Nat.lt_succ_of_le ((col_le _ j).trans ht.le))

private theorem encode_iff (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (M : BoundedTable d e n) (c : Bounded e n) :
    columnOK v π.2 c ∧ Fits u π.1 (rows (entries M)) ∧ cols (entries M) = values c ↔
      Valid u v π.1 π.2 M ∧ c = encodeCols M := by
  constructor
  · rintro ⟨⟨ht,hv⟩,hu,hc⟩
    rw [← hc, mass_cols] at ht
    rw [← hc] at hv
    exact ⟨⟨ht,hu,hv⟩, funext fun j =>
      Fin.ext (congrFun (hc.symm.trans (encode_eq _ ht).symm) j)⟩
  · rintro ⟨⟨ht,hu,hv⟩,rfl⟩
    rw [columnOK, encode_eq _ ht, mass_cols]
    exact ⟨⟨ht,hv⟩,hu,rfl⟩

/-- Accumulation for a subset of column vectors, before restoring the sign. -/
def finish (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (cs : Finset (Bounded e n)) : ℤ[X] :=
  ∑ c ∈ cs, if columnOK v π.2 c then run n (schedule e u π.1) start (values c) else 0

theorem finish_eq (u : Coordinates d) (v : Coordinates e) (π : PermPair d e)
    (cs : Finset (Bounded e n)) :
    finish u v π cs =
      ∑ M : BoundedTable d e n, if Valid u v π.1 π.2 M ∧ encodeCols M ∈ cs
        then weight M else 0 := by
  unfold finish
  simp only [run_start n _ (schedule_nodup e u π.1) (schedule_all u π.1),
    schedule_passes, Finset.ite_sum_zero, ← ite_and, encode_iff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : Valid u v π.1 π.2 M <;> simp [h]

/-- Restore the signs of the permutations and sum. -/
def polynomial (n : ℕ) (u : Coordinates d) (v : Coordinates e) : ℤ[X] :=
  ∑ π : PermPair d e, C (orientation u v π) *
    finish u v π (Finset.univ : Finset (Bounded e n))

theorem polynomial_eq_witnesses (n : ℕ) (u : Coordinates d) (v : Coordinates e) :
    polynomial n u v =
      ∑ x ∈ witnesses n u v, C (epsilon u v x) * ∏ p, factor p (table x p) := by
  rw [polynomial, Fintype.sum_prod_type, group_witnesses]
  simp [finish_eq, orientation]

theorem polynomial_eq_series (n : ℕ) (u : Coordinates d) (v : Coordinates e) :
    polynomial n u v = series (n+1) (matrixCoeff n u v) :=
  (polynomial_eq_witnesses n u v).trans (witnesses_polynomial n u v).symm

end
end HookLean.RowDP
