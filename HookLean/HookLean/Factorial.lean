import HookLean.Basic
import HookLean.Univariate

/-!
Factorials needed to clear denominators in the power-sum expansion.
We prove the two-part divisibility directly from Pascal's recurrence.
-/

namespace HookLean

/-- The product of the individual factorials of a multi-index. -/
def multiFact : List Nat → Nat
  | [] => 1
  | a :: as => fact a * multiFact as

theorem multiFact_pos (as : List Nat) : 0 < multiFact as := by
  induction as with
  | nil => exact Nat.one_pos
  | cons a _ ih => exact Nat.mul_pos (fact_pos a) ih

/-- The quotient is the binomial coefficient choosing a objects out of a+b. -/
theorem fact_mul_fact_dvd (a b : Nat) : fact a * fact b ∣ fact (a + b) := by
  induction a generalizing b with
  | zero => simp [fact]
  | succ a iha =>
    induction b with
    | zero => simp [fact]
    | succ b ihb =>
      have left : fact (a+1) * fact (b+1) ∣ (a+1) * fact (a+(b+1)) := by
        rw [fact.eq_2 a, Nat.mul_assoc]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) (iha (b+1))
      have right : fact (a+1) * fact (b+1) ∣ (b+1) * fact ((a+1)+b) := by
        rw [fact.eq_2 b, Nat.mul_left_comm]
        exact Nat.mul_dvd_mul (Nat.dvd_refl _) ihb
      rw [show (a+1)+b = a+(b+1) by omega] at right
      change fact (a+1) * fact (b+1) ∣ (a+1+(b+1)) * fact ((a+1)+b)
      rw [Nat.add_mul, show a+1+b = a+(b+1) by omega]
      exact Nat.dvd_add left right

theorem fact_dvd_fact {a b : Nat} (h : a ≤ b) : fact a ∣ fact b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (fact_mul_fact_dvd a c)

/-- With positive weights, the product of factorials divides the weighted total factorial. -/
theorem multiFact_dvd {ws as : List Nat} (hp : ∀ w ∈ ws, 0 < w)
    (hl : as.length = ws.length) : multiFact as ∣ fact (wt ws as) := by
  induction as generalizing ws with
  | nil => simp [multiFact]
  | cons a as ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      have hw : 1 ≤ w := hp w (by simp)
      have ha : a ≤ w*a := by simpa using Nat.mul_le_mul_right a hw
      have tail := ih (fun t ht => hp t (List.mem_cons_of_mem _ ht)) (by simpa using hl)
      exact Nat.dvd_trans (Nat.mul_dvd_mul (fact_dvd_fact ha) tail)
        (fact_mul_fact_dvd (w*a) (wt ws as))

end HookLean
