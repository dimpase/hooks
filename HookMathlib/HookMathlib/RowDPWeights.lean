import HookMathlib.ExpansionMatrixPlans
import HookMathlib.MatrixSplit

/-!
# Row DP: paired margins and signs

Once the two permutations are fixed, a complete matrix determines the sizes
of all the sign blocks. The sign of each plan is a constant times the parity
of its sign-block sizes. In the product of the two signs, the variable part
is precisely the parity of the entries in cells of opposite parities.
-/

namespace HookLean.RowDP

open Hooks Polynomial
open Young (interleave interleave_margin interleave_mark)

variable {d e n : ℕ}

abbrev Perm (d : ℕ) := Equiv.Perm (Fin d)
abbrev Sums (d : ℕ) := Fin (2*d) → ℕ

/-- The required total of a row pair (or a column pair). -/
def pairSize (u : Coordinates d) (σ : Perm d) (i : Fin d) : ℕ :=
  u.arm i + u.leg (σ i) + 1

def PairOK (u : Coordinates d) (σ : Perm d) (r : Sums d) (i : Fin d) : Prop :=
  r (interleave d (i,true)) ≤ u.leg (σ i) ∧
    r (interleave d (i,true)) + r (interleave d (i,false)) = pairSize u σ i

def Fits (u : Coordinates d) (σ : Perm d) (r : Sums d) : Prop :=
  ∀ i, PairOK u σ r i

instance (u : Coordinates d) (σ : Perm d) (r : Sums d) : Decidable (Fits u σ r) := by
  unfold Fits PairOK
  infer_instance

/-- The even-numbered entries recover the choices. The modulus makes
the function total. On the matrices of size `n` it has no effect. -/
def recover (n : ℕ) (r : Sums d) : Fin d → Fin (n+1) := fun i =>
  ⟨r (interleave d (i,true)) % (n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩

theorem recover_eq (r : Sums d) (hr : ∀ i, r i ≤ n) (i : Fin d) :
    (recover n r i).val = r (interleave d (i,true)) :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hr _))

theorem allowed_iff (u : Coordinates d) (σ : Perm d) (k : Fin d → Fin (n+1))
    (r : Sums d) (hr : ∀ i, r i ≤ n) :
    allowed u (σ,k) ∧ r = margin u (σ,k) ↔ Fits u σ r ∧ k = recover n r := by
  constructor
  · rintro ⟨ha, rfl⟩
    constructor
    · intro i
      have hi : (k i).val ≤ u.leg (σ i) := ha i
      simp only [PairOK, pairSize, interleave_margin, ↓reduceIte, Bool.false_eq_true]
      exact ⟨hi, by omega⟩
    · funext i
      apply Fin.ext
      rw [recover_eq _ hr, interleave_margin]
      rfl
  · rintro ⟨hf, rfl⟩
    constructor
    · intro i
      exact (recover_eq _ hr i).le.trans (hf i).1
    · funext j
      obtain ⟨⟨i,b⟩, rfl⟩ := (interleave d).surjective j
      have hi := (hf i).2
      unfold pairSize at hi
      rw [interleave_margin]
      cases b <;> simp only [recover_eq _ hr, ↓reduceIte, Bool.false_eq_true]
      omega

/-- This part of the plan sign depends only on the permutation and the legs. -/
def fixedSign (u : Coordinates d) (σ : Perm d) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * (-1) ^ (∑ i, u.leg i)

theorem fixedSign_abs (u : Coordinates d) (σ : Perm d) :
    (fixedSign u σ).natAbs = 1 := by
  simp [fixedSign, Int.natAbs_mul, Int.natAbs_pow]

private def marginSign (r : Sums d) : ℤ :=
  ∏ i, if mark i then (-1 : ℤ) ^ r i else 1

private theorem sign_eq (u : Coordinates d) (P : Plan d n) (ha : allowed u P) :
    sign u P = fixedSign u P.1 * marginSign (margin u P) := by
  have hmargin : marginSign (margin u P) = (-1 : ℤ) ^ (∑ i, (P.2 i).val) := by
    rw [marginSign, ← Equiv.prod_comp (interleave d), Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, interleave_mark, interleave_margin, ↓reduceIte,
      Bool.false_eq_true, mul_one, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i, u.leg i =
      (∑ i, (u.leg (P.1 i) - (P.2 i).val)) + (∑ i, (P.2 i).val) := by
    rw [← Equiv.sum_comp P.1 u.leg, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Nat.sub_add_cancel (ha i)).symm
  rw [sign, fixedSign, hmargin, hsum, pow_add, mul_assoc, mul_assoc, ← mul_pow]
  simp

def cellSign (p : Cell d e) (m : ℕ) : ℤ :=
  if opposite p then (-1) ^ m else 1

private theorem cellSign_eq (p : Cell d e) (m : ℕ) :
    cellSign p m = (if mark p.1 then (-1 : ℤ) ^ m else 1) *
      (if mark p.2 then (-1 : ℤ) ^ m else 1) := by
  rcases Nat.mod_two_eq_zero_or_one p.1.val with hi | hi <;>
    rcases Nat.mod_two_eq_zero_or_one p.2.val with hj | hj <;>
    simp [cellSign, opposite, mark, hi, hj, ← mul_pow]

private theorem marginSign_mul (M : Hooks.Table d e) :
    marginSign (rows M) * marginSign (cols M) = ∏ p, cellSign p (M p) := by
  simp_rw [cellSign_eq]
  rw [Finset.prod_mul_distrib, Fintype.prod_prod_type, Fintype.prod_prod_type_right]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    cases hi : mark i <;> simp [rows, hi, Finset.prod_pow_eq_pow_sum]
  · refine Finset.prod_congr rfl fun j _ => ?_
    cases hj : mark j <;> simp [cols, hj, Finset.prod_pow_eq_pow_sum]

noncomputable section

/-- The signed contribution of one cell to the undivided polynomial. -/
def signedFactor (p : Cell d e) (m : ℕ) : ℤ[X] := C (cellSign p m) * factor p m

@[simp] theorem signedFactor_zero (p : Cell d e) : signedFactor p 0 = 1 := by
  simp [signedFactor, cellSign, factor]

def weight (M : BoundedTable d e n) : ℤ[X] :=
  ∏ p, signedFactor p (entries M p)

theorem weight_zero : weight (0 : BoundedTable d e n) = 1 := by
  simp [weight, entries]

theorem weight_eq (M : BoundedTable d e n) :
    weight M = C (∏ p, cellSign p (entries M p)) * ∏ p, factor p (entries M p) := by
  simp only [weight, signedFactor, Finset.prod_mul_distrib, map_prod]

theorem witness_weight (u : Coordinates d) (v : Coordinates e)
    {x : Witness d e n} (hx : x ∈ witnesses n u v) :
    C (epsilon u v x) * (∏ p, factor p (table x p)) =
      C (fixedSign u x.1.1 * fixedSign v x.2.1.1) * weight x.2.2 := by
  obtain ⟨_, ha, hb, hr, hc⟩ := mem_witnesses.mp hx
  rw [weight_eq, epsilon, sign_eq _ _ ha, sign_eq _ _ hb, ← hr, ← hc,
    mul_mul_mul_comm, marginSign_mul, map_mul, mul_assoc]
  rfl

end

theorem total_rows (M : Hooks.Table d e) : (∑ i, rows M i) = total M := by
  rw [total, Fintype.sum_prod_type]
  rfl

theorem total_cols (M : Hooks.Table d e) : (∑ j, cols M j) = total M := by
  rw [total, Fintype.sum_prod_type_right]
  rfl

theorem row_le (M : Hooks.Table d e) (i : Fin (2*d)) : rows M i ≤ total M := by
  rw [← total_rows]
  exact Finset.single_le_sum (f := rows M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem col_le (M : Hooks.Table d e) (j : Fin (2*e)) : cols M j ≤ total M := by
  rw [← total_cols]
  exact Finset.single_le_sum (f := cols M) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

end HookLean.RowDP
