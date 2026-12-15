import Std

/-!
Forward differences on integer-valued functions.  The proofs use only
the discrete product rule with one linear factor.
-/

namespace HookLean

/-- The factorial, including the value 1 in degree zero. -/
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

/-- Iterated forward difference evaluated at a nonnegative integer. -/
def diff : Nat → (Nat → Int) → Nat → Int
  | 0, f, x => f x
  | k+1, f, x => diff k f (x+1) - diff k f x

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem diff_add (k : Nat) (f g : Nat → Int) (x : Nat) :
    diff k (fun t => f t + g t) x = diff k f x + diff k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; omega

theorem diff_sub (k : Nat) (f g : Nat → Int) (x : Nat) :
    diff k (fun t => f t - g t) x = diff k f x - diff k g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [diff, ih]; omega

theorem diff_const_mul (k : Nat) (c : Int) (f : Nat → Int) (x : Nat) :
    diff k (fun t => c * f t) x = c * diff k f x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Int.mul_sub]

theorem diff_mul_const (k : Nat) (f : Nat → Int) (c : Int) (x : Nat) :
    diff k (fun t => f t * c) x = diff k f x * c := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => simp only [diff, ih, Int.sub_mul]

/-- A forward-difference product rule with one linear factor. -/
theorem diff_mul_id (k : Nat) (f : Nat → Int) (x : Nat) :
    diff (k + 1) (fun t => f t * (t : Int)) x =
      diff (k + 1) f x * (x : Int) + ((k : Int) + 1) * diff k f (x + 1) := by
  induction k generalizing x with
  | zero =>
    simp only [diff, Int.natCast_add, Int.natCast_one, Int.natCast_zero]
    grind
  | succ k ih =>
    change diff (k + 1) (fun t => f t * (t : Int)) (x + 1) -
      diff (k + 1) (fun t => f t * (t : Int)) x = _
    rw [ih, ih]
    simp only [diff, Int.natCast_add, Int.natCast_one]
    grind

/-- The difference whose order equals the exponent is the factorial. -/
theorem diff_pow_self (a x : Nat) :
    diff a (fun t => (t : Int)^a) x = (fact a : Int) := by
  induction a generalizing x with
  | zero => simp [diff, fact]
  | succ a ih =>
    simp only [Int.pow_succ, diff_mul_id]
    rw [show diff (a + 1) (fun t => (t : Int)^a) x = 0 from by rw [diff, ih, ih, Int.sub_self]]
    simp [ih, fact]

/-- The differences of all higher orders vanish. -/
theorem diff_pow_lt {b a : Nat} (h : b < a) (x : Nat) :
    diff a (fun t => (t : Int)^b) x = 0 := by
  induction a generalizing x with
  | zero => omega
  | succ a ih =>
    rw [diff]
    by_cases e : b = a
    · subst b
      rw [diff_pow_self, diff_pow_self, Int.sub_self]
    · rw [ih (by omega), ih (by omega), Int.sub_self]

/-- A difference of order k at x uses only the k+1 samples from x through x+k. -/
theorem diff_congr (k : Nat) {f g : Nat → Int} (x : Nat)
    (h : ∀ t, x ≤ t → t ≤ x + k → f t = g t) :
    diff k f x = diff k g x := by
  induction k generalizing x with
  | zero => exact h x (Nat.le_refl x) (Nat.le_refl x)
  | succ k ih =>
    rw [diff, diff, ih (x+1) (fun t l u => h t (by omega) (by omega)),
        ih x (fun t l u => h t l (by omega))]

/-- Each difference increases the required magnitude bound by at most a factor of two. -/
theorem diff_abs_bound (k : Nat) (f : Nat → Int) (x B : Nat)
    (h : ∀ t, x ≤ t → t ≤ x + k → (f t).natAbs ≤ B) :
    (diff k f x).natAbs ≤ 2^k * B := by
  induction k generalizing x with
  | zero => simpa [diff] using h x (Nat.le_refl x) (Nat.le_refl x)
  | succ k ih =>
    rw [diff, Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, Nat.two_mul]
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    exact Nat.add_le_add
      (ih (x+1) (fun t l u => h t (by omega) (by omega)))
      (ih x (fun t l u => h t l (by omega)))

end HookLean
