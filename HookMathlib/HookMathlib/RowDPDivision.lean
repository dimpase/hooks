import HookMathlib.RowDPExecute

/-!
# Exact division of the coefficient vector by `1 + X`

The constant coefficient is copied. At degree `k+1` subtract the
quotient's coefficient at degree `k` from the numerator. The value at
degree `n` is included, giving exactly `n` subtractions.
-/

namespace HookLean.RowDP

open Polynomial Work
variable {d e n B : ℕ}

def readDegree (F : Degrees n) (i : ℕ) : ℤ := if h : i ≤ n then F ⟨i,Nat.lt_succ_of_le h⟩ else 0

def through (G : ℕ → ℤ) (k : ℕ) : ℕ → ℤ := fun i => if i ≤ k then G i else 0

def divide (F : Degrees n) : ℕ → Work (ℕ → ℤ)
  | 0 => ret (through (readDegree F) 0)
  | k+1 => (divide F k).seq fun G =>
    (arith true (readDegree F (k+1)) (G k)).map (Function.update G (k+1))

private theorem through_succ (G : ℕ → ℤ) (k : ℕ) :
    Function.update (through G k) (k+1) (G (k+1)) = through G (k+1) := by
  funext i
  by_cases hi : i = k+1
  · simp [hi, through]
  · rw [Function.update_of_ne hi]
    simp only [through]
    split <;> split <;> first | rfl | omega

theorem divide_verified (F : Degrees n) (G : ℕ → ℤ)
    (hz : readDegree F 0 = G 0)
    (hs : ∀ k < n, readDegree F (k+1) = G (k+1) + G k)
    (hf : ∀ i ≤ n, (readDegree F i).natAbs ≤ B)
    (hg : ∀ i ≤ n, (G i).natAbs ≤ B)
    (k : ℕ) (hk : k ≤ n) :
    (divide F k).Verified (through G k) k B := by
  induction k with
  | zero =>
    have h : through (readDegree F) 0 = through G 0 := by
      funext i
      cases i <;> simp [through, hz]
    rw [divide, h]
    exact ret_verified _ _ _
  | succ k ih =>
    have hstep := arith_verified true (readDegree F (k+1)) (G k) (w := G (k+1))
      (by simp [hs k hk]) (hf _ hk) (hg _ (by omega)) (hg _ hk)
    rw [divide]
    apply (ih (by omega)).seq
    rw [show through G k k = G k from ite_eq_left le_rfl, ← through_succ]
    exact hstep.map _

def calculate (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e) : Work (ℕ → ℤ) :=
  (numerator n u v).seq fun F => divide F n

def budget (d e n : ℕ) : ℕ := d.factorial * e.factorial * pairBudget d e n + n

private theorem coeff_le_numerator (P : ℤ[X]) (hpos : ∀ i, 0 ≤ P.coeff i) (i : ℕ) :
    (P.coeff i).natAbs ≤ (((1+X)*P).coeff i).natAbs := by
  rw [add_mul, one_mul, coeff_add]
  have hx : 0 ≤ (X * P).coeff i := by
    cases i with
    | zero => simp
    | succ i => rw [coeff_X_mul]; exact hpos i
  have := hpos i
  omega

theorem calculate_verified (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e)
    (P : ℤ[X]) (hP : polynomial n u v = (1 + X) * P) (hpos : ∀ i, 0 ≤ P.coeff i) :
    (calculate n u v).Verified (through P.coeff n) (budget d e n) (2 * bound d e n) := by
  let F : Degrees n := fun a => (polynomial n u v).coeff a.val
  have hF (i : ℕ) (hi : i ≤ n) : readDegree F i = (polynomial n u v).coeff i := by
    simp [readDegree, F, hi]
  have hf (i : ℕ) (hi : i ≤ n) : (readDegree F i).natAbs ≤ bound d e n := by
    rw [hF i hi]
    exact polynomial_bound n u v i
  have hg (i : ℕ) (_ : i ≤ n) : (P.coeff i).natAbs ≤ bound d e n := by
    apply (coeff_le_numerator P hpos i).trans
    rw [← hP]
    exact polynomial_bound _ _ _ _
  have hz : readDegree F 0 = P.coeff 0 := by
    rw [hF _ (Nat.zero_le _), hP, add_mul, one_mul, coeff_add, coeff_X_mul_zero, add_zero]
  have hs (k : ℕ) (hk : k < n) : readDegree F (k+1) = P.coeff (k+1) + P.coeff k := by
    rw [hF _ hk, hP, add_mul, one_mul, coeff_add, coeff_X_mul]
  rw [calculate, budget]
  apply (numerator_verified n u v).seq
  exact (divide_verified F P.coeff hz hs hf hg n le_rfl).relax le_rfl
    (Nat.le_mul_of_pos_left _ (by decide))

/-- Choose the smaller dimension for the column-vector state. -/
def compute (n : ℕ) (u : Hooks.Coordinates d) (v : Hooks.Coordinates e) : Work (ℕ → ℤ) :=
  if e ≤ d then calculate n u v else calculate n v u

end HookLean.RowDP
