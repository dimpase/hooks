import HookLean.ClassBound

/-!
# Bit lower bound from the double-hook equality criterion

We assume only the sufficient direction of (1.4), in the case of a square
and a leg no longer than the arm. We construct an explicit family of
rank-two inputs for Corollary 1.5. The sum charges zero bits for zero
entries, so requiring a digit for each zero can only increase the cost.
-/

namespace HookLean.Extremal
open ClassBound

/-- The term 3 + 3 (-1)^(j(j+1)/2) in (1.3). -/
def correction (j : Nat) : Nat :=
  if j * (j+1) / 2 % 2 = 0 then 6 else 0

/-- The negative term is subtracted last. The next lemmas verify that
neither natural subtraction nor integer division loses information. -/
def Q (j : Nat) := (j^4 + 2*j^3 + 19*j + correction j - 4*j^2) / 6

private theorem nonnegative_tail (j : Nat) : 4*j^2 ≤ 2*j^3 + 19*j := by
  by_cases hj : j < 2
  · have : j = 0 ∨ j = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have h := Nat.mul_le_mul_left (j^2) (show 2 ≤ j by omega)
    rw [Nat.pow_succ j 2]
    omega

private theorem residue (j : Nat) :
    (j^4 + 2*j^3 + 19*j) % 6 = (4*j^2) % 6 := by
  rw [Nat.add_mod, Nat.add_mod (j^4) (2*j^3), Nat.pow_mod j 4, Nat.mul_mod 2, Nat.pow_mod j 3,
      Nat.mul_mod 19, Nat.mul_mod 4, Nat.pow_mod j 2]
  have h : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  rcases h with e | e | e | e | e | e <;> rw [e] <;> decide

theorem Q_exact (j : Nat) : 6 * Q j + 4*j^2 = j^4 + 2*j^3 + 19*j + correction j := by
  have h := nonnegative_tail j
  have hmod := residue j
  have hc : correction j = 0 ∨ correction j = 6 := by unfold correction; split <;> simp
  have hd : 6 ∣ j^4 + 2*j^3 + 19*j + correction j - 4*j^2 := by
    apply Nat.dvd_of_mod_eq_zero
    omega
  rw [Q, Nat.mul_div_cancel' hd]
  omega

theorem quartic_le (j : Nat) : j^4 / 6 ≤ Q j := by
  have := nonnegative_tail j
  have := Q_exact j
  omega


/-- Row lengths of the double hook (A,B,2^C,1^D). -/
def double (A B C D : Nat) : List Nat :=
  A :: B :: (List.replicate C 2 ++ List.replicate D 1)

/-- Characterization of a partition of Durfee rank exactly two by its rows. -/
def RankTwo (lam : List Nat) : Prop :=
  ∃ A B C D, B ≤ A ∧ 2 ≤ B ∧ lam = double A B C D

def hook (n a : Nat) : List Nat := (n-a) :: List.replicate a 1

def witness (m t : Nat) := double (2*m+2+t) (m+2) m m

theorem witness_size (m t : Nat) : (witness m t).sum = 6*m+4+t := by
  simp only [witness, double, List.sum_cons, List.sum_append, List.sum_replicate_nat]
  omega

theorem witness_rank (m t : Nat) : RankTwo (witness m t) :=
  ⟨_, _, m, m, show m+2 ≤ 2*m+2+t by omega, by omega, rfl⟩

theorem hook_size {n a : Nat} (ha : a < n) : (hook n a).sum = n := by
  rw [hook, List.sum_cons, List.sum_replicate_nat]
  omega

def gaps (A B C D : Nat) := [A-B, B-2, C, D]

theorem witness_gaps (m t : Nat) : gaps (2*m+2+t) (m+2) m m = [m+t,m,m,m] := by
  rw [gaps, show 2*m+2+t - (m+2) = m+t by omega, show m+2-2=m by omega]

abbrev Coefficient := List Nat → List Nat → List Nat → Nat

/-- The sufficient direction of the equality criterion of Theorem 1.4 for
a double-hook square and positive leg a at most as long as the arm. -/
def EqualityCase (g : Coefficient) : Prop :=
  ∀ A B C D a : Nat, B ≤ A → 2 ≤ B → 0 < a →
    2*a+1 ≤ (double A B C D).sum →
    (∀ x ∈ gaps A B C D, (a+1)/2 ≤ x) →
    g (double A B C D) (double A B C D) (hook (double A B C D).sum a) = Q a

/-- The entire interval m through 2m attains the quartic. -/
theorem interval_eq {g : Coefficient} (h : EqualityCase g) {m t a : Nat}
    (hm : 0 < m) (lo : m ≤ a) (hi : a ≤ 2*m) :
    g (witness m t) (witness m t) (hook (6*m+4+t) a) = Q a := by
  rw [← witness_size]
  apply h _ _ _ _ _ (by omega) (by omega) (by omega)
  · change 2*a+1 ≤ (witness m t).sum
    rw [witness_size]
    omega
  · intro x hx
    rw [witness_gaps] at hx
    simp at hx
    omega

theorem interval_quartic {g : Coefficient} (h : EqualityCase g) {m t a : Nat}
    (hm : 0 < m) (lo : m ≤ a) (hi : a ≤ 2*m) :
    m^4 / 6 ≤ g (witness m t) (witness m t) (hook (6*m+4+t) a) := by
  rw [interval_eq h hm lo hi]
  exact Nat.le_trans (Nat.div_le_div_right (Nat.pow_le_pow_left lo 4)) (quartic_le a)

private theorem interval_large {g : Coefficient} (h : EqualityCase g) {m t a : Nat}
    (hm : 4 ≤ m) (ht : t < 6) (lo : m ≤ a) (hi : a ≤ 2*m) :
    6*m+4+t ≤ g (witness m t) (witness m t) (hook (6*m+4+t) a) := by
  apply Nat.le_trans _ (interval_quartic h (by omega) lo hi)
  have h₁ : 64 ≤ m^3 := Nat.pow_le_pow_left hm 3
  have h₂ := Nat.mul_le_mul_right m h₁
  rw [Nat.pow_succ m 3]
  omega

/-- Total number of magnitude bits in the n separately written entries. -/
def digits (g : Coefficient) (lam : List Nat) : Nat :=
  ((List.range lam.sum).map (fun a => bits (g lam lam (hook lam.sum a)))).sum


private theorem block_bound (f : Nat → Nat) (m n B : Nat) (hlen : 2*m+1 ≤ n)
    (h : ∀ a, m ≤ a → a ≤ 2*m → B ≤ f a) :
    (m+1)*B ≤ ((List.range n).map f).sum := by
  have first (i : Nat) (hi : i ≤ m+1) :
      i*B ≤ ((List.range (m+i)).map f).sum := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.add_succ m i, List.range_succ, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (h (m+i) (by omega) (by omega))
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show m+(m+1) ≤ n by omega)
  rw [List.range_add (n := m+(m+1)) (m := j), List.map_append, List.sum_append]
  exact Nat.le_trans (first (m+1) (Nat.le_refl _)) (Nat.le_add_right _ _)

theorem digits_witness {g : Coefficient} (h : EqualityCase g) {m t : Nat}
    (hm : 4 ≤ m) (ht : t < 6) :
    (m+1) * bits (6*m+4+t) ≤ digits g (witness m t) := by
  rw [digits, witness_size]
  apply block_bound _ _ _ _ (by omega)
  intro a lo hi
  exact bits_le_of_lt (Nat.lt_of_le_of_lt (interval_large h hm ht lo hi) (lt_two_pow_bits _))

/-- Conditional lower bound in Corollary 1.5. For every n ≥ 28 one and
the same rank-two input pair has at least floor(n/6) entries each needing
at least bits(n) output bits. -/
theorem output_lower {g : Coefficient} (h : EqualityCase g) {n : Nat} (hn : 28 ≤ n) :
    ∃ lam, RankTwo lam ∧ lam.sum = n ∧ (n / 6) * bits n ≤ digits g lam := by
  let m := (n-4)/6
  let t := (n-4)%6
  have he : n = 6*m+4+t := by unfold m t; omega
  have hm : 4 ≤ m := by unfold m; omega
  have ht : t < 6 := Nat.mod_lt _ (by decide)
  refine ⟨witness m t, witness_rank m t, (witness_size m t).trans he.symm, ?_⟩
  have hcount : n/6 ≤ m+1 := by omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ hcount)
  rw [he]
  exact digits_witness h hm ht

end HookLean.Extremal

