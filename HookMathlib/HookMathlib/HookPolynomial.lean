module

public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.BigOperators

/-!
# The hook polynomial, Theorem 1.2 and Section 6.1

The starting identity is the character decomposition of the exterior
powers of the permutation representation into signed products over
matrix cells. We prove the rest of the polynomial calculation over ℤ,
including cancellation, the shifted binomial coefficient with both
zero conventions, its support and the bound on each signed term.
-/

@[expose] public section

namespace HookLean.Hooks

open Polynomial

abbrev Cell (d e : ℕ) := Fin (2 * d) × Fin (2 * e)
abbrev Table (d e : ℕ) := Cell d e → ℕ

variable {d e : ℕ}

/-- Both indices start at zero. Shifting both by one preserves opposite parity. -/
def opposite (p : Cell d e) : Prop := p.1.val % 2 ≠ p.2.val % 2

instance (p : Cell d e) : Decidable (opposite p) := by unfold opposite; infer_instance

def occupied (m : ℕ) : ℕ := if m ≠ 0 then 1 else 0

/-- The natural subtraction vanishes for an empty cell as well as a singleton. -/
def shift (p : Cell d e) (m : ℕ) : ℕ := if opposite p then m - 1 else 0

def total (M : Table d e) : ℕ := ∑ p, M p
def h (M : Table d e) : ℕ := ∑ p, occupied (M p)
def w (M : Table d e) : ℕ := ∑ p, shift p (M p)

/-- The sum of the indicators counts the occupied cells. -/
theorem h_counts (M : Table d e) :
    h M = (Finset.univ.filter fun p => M p ≠ 0).card := by
  simp only [h, occupied, Finset.sum_boole, Nat.cast_id]

theorem h_le (M : Table d e) : h M ≤ 4*d*e := by
  rw [h_counts]
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact le_of_eq (by rw [show (4 : ℕ) = 2*2 by decide]; ac_rfl)

theorem h_pos (M : Table d e) (hn : 0 < total M) : 0 < h M := by
  rw [h_counts, Finset.card_pos]
  by_contra he
  have hempty : ∀ p, M p = 0 := by
    intro p
    by_contra hne
    exact he ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  simp [total, hempty] at hn

theorem w_add_h_le (M : Table d e) : w M + h M ≤ total M := by
  rw [w, h, total, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  unfold shift occupied
  split <;> split <;> omega

/-- A matrix contributes zero below its shift and above its last degree. -/
def binomial (M : Table d e) (a : ℕ) : ℕ :=
  if w M ≤ a then (h M - 1).choose (a - w M) else 0

theorem binomial_pos (M : Table d e) (hn : 0 < total M) (a : ℕ) :
    0 < binomial M a ↔ w M ≤ a ∧ a < w M + h M := by
  have := h_pos M hn
  unfold binomial
  split
  · by_cases hu : a - w M ≤ h M - 1
    · exact iff_of_true (Nat.choose_pos hu) (by omega)
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      omega
  · omega

theorem binomial_bound (M : Table d e) (a : ℕ) (ε : ℤ) (hε : ε.natAbs ≤ 1) :
    (ε * (binomial M a : ℤ)).natAbs ≤ 2 ^ (4*d*e - 1) := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  refine (Nat.mul_le_mul_right _ hε).trans ?_
  rw [one_mul, binomial]
  split
  · exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right (h_le M) 1))
  · exact Nat.zero_le _

noncomputable section

/-- The local exterior-power factor for one cell. -/
def factor (p : Cell d e) (m : ℕ) : ℤ[X] :=
  if m = 0 then 1
  else if opposite p then X ^ (m - 1) * (1 + X) else 1 + X

theorem factor_eq (p : Cell d e) (m : ℕ) :
    factor p m = X ^ shift p m * (1 + X) ^ occupied m := by
  by_cases hm : m = 0 <;> by_cases hp : opposite p <;> simp [factor, shift, occupied, hm, hp]

theorem product_eq (M : Table d e) :
    (∏ p, factor p (M p)) = X ^ w M * (1 + X) ^ h M := by
  simp only [factor_eq, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w, h]

/-- The matrix polynomial after removing the common factor of 1 + X. -/
def contribution (M : Table d e) : ℤ[X] := X ^ w M * (1 + X) ^ (h M - 1)

theorem coeff_contribution (M : Table d e) (a : ℕ) :
    (contribution M).coeff a = (binomial M a : ℤ) := by
  rw [contribution, coeff_X_pow_mul', coeff_one_add_X_pow, binomial]
  split <;> simp

theorem degree_bound (M : Table d e) (hn : 0 < total M) :
    (contribution M).natDegree ≤ total M - 1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  have hzero : binomial M a = 0 := by
    have := w_add_h_le M
    exact Nat.eq_zero_of_not_pos (fun hp => by
      have := (binomial_pos M hn a).mp hp
      omega)
  rw [coeff_contribution, hzero, Nat.cast_zero]

theorem product_eq_contribution (M : Table d e) (hn : 0 < total M) :
    (∏ p, factor p (M p)) = (1 + X) * contribution M := by
  have he := Nat.sub_add_cancel (h_pos M hn)
  rw [product_eq, contribution, mul_left_comm (1 + X) (X ^ w M), ← pow_succ', he]

/-- A finite list of hook multiplicities as a single polynomial. -/
def series (n : ℕ) (G : ℕ → ℤ) : ℤ[X] :=
  ∑ a ∈ Finset.range n, C (G a) * X ^ a

theorem coeff_series {n a : ℕ} (G : ℕ → ℤ) (ha : a < n) :
    (series n G).coeff a = G a := by
  rw [series, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, ite_eq_left ha]

variable {ι : Type*} {S : Finset ι} {M : ι → Table d e} {ε : ι → ℤ}
variable {n : ℕ} {G : ℕ → ℤ}

/-- The input from the character decomposition. Indices in S distinguish
all choices of the two lists of margins and of a matrix with those margins,
even when they give the same table. Each ε is the product of the list signs. -/
def exteriorIdentity (n : ℕ) (G : ℕ → ℤ) (S : Finset ι)
    (M : ι → Table d e) (ε : ι → ℤ) : Prop :=
  (1 + X) * series n G = ∑ i ∈ S, C (ε i) * ∏ p, factor p (M i p)

/-- Polynomial division by the common factor is justified by
cancellation in the integral domain of integer polynomials. -/
theorem series_eq (hn : 0 < n) (ht : ∀ i ∈ S, total (M i) = n)
    (he : exteriorIdentity n G S M ε) :
    series n G = ∑ i ∈ S, C (ε i) * contribution (M i) := by
  have hne : (1 + X : ℤ[X]) ≠ 0 := by
    simpa only [C_1, add_comm X] using X_add_C_ne_zero (1 : ℤ)
  apply mul_left_cancel₀ hne
  rw [Finset.mul_sum]
  refine Eq.trans he ?_
  apply Finset.sum_congr rfl
  intro i hi
  rw [product_eq_contribution (M i) (by rwa [ht i hi]), mul_left_comm]

/-- Theorem 1.2, equation (1.2), assuming the exterior-power identity.
The guarded binomial below is zero if the requested degree is too small. -/
theorem signed_binomial (hn : 0 < n) (ht : ∀ i ∈ S, total (M i) = n)
    (he : exteriorIdentity n G S M ε) {a : ℕ} (ha : a < n) :
    G a = ∑ i ∈ S, ε i * (binomial (M i) a : ℤ) := by
  rw [← coeff_series G ha, series_eq hn ht he, finsetSum_coeff]
  exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_contribution]

end

/-! ## Counting terms by free entries -/

/-- Encode a list of margins by its permutation and one size per pair.
Allowing every size from 0 through n gives an upper bound. -/
abbrev Plan (d n : ℕ) := Equiv.Perm (Fin d) × (Fin d → Fin (n+1))

def rows (M : Table d e) (i : Fin (2*d)) : ℕ := ∑ j, M (i,j)
def cols (M : Table d e) (j : Fin (2*e)) : ℕ := ∑ i, M (i,j)

private theorem last_eq {r : ℕ} (p : Fin r) {f g : Fin r → ℕ}
    (hs : ∑ i, f i = ∑ i, g i) (hh : ∀ i, i ≠ p → f i = g i) :
    f p = g p := by
  have ht : ∑ i ∈ Finset.univ.erase p, f i = ∑ i ∈ Finset.univ.erase p, g i :=
    Finset.sum_congr rfl fun i hi => hh i (Finset.mem_erase.mp hi).1
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ p),
    ← Finset.sum_erase_add _ g (Finset.mem_univ p), ht] at hs
  exact Nat.add_left_cancel hs

/-- Fixed margins and the rectangle obtained by deleting one row and one
column uniquely determine the entire matrix. -/
theorem table_ext (r : Fin (2*d)) (c : Fin (2*e)) {A B : Table d e}
    (hr : rows A = rows B) (hc : cols A = cols B)
    (hfree : ∀ i j, i ≠ r → j ≠ c → A (i,j) = B (i,j)) : A = B := by
  have hs (i : Fin (2*d)) (hi : i ≠ r) (j : Fin (2*e)) : A (i,j) = B (i,j) := by
    by_cases hj : j = c
    · subst j
      exact last_eq c (f := fun t => A (i,t)) (g := fun t => B (i,t))
        (congrFun hr i) (fun t ht => hfree i t hi ht)
    · exact hfree i j hi hj
  funext ⟨i,j⟩
  by_cases hi : i = r
  · subst i
    exact last_eq r (f := fun t => A (t,j)) (g := fun t => B (t,j))
      (congrFun hc j) (fun t ht => hs t ht j)
  · exact hs i hi j

private theorem free_exponent {d e : ℕ} (hd : 0 < d) (he : 0 < e) :
    d + e + (2*d - 1) * (2*e - 1) = 4*d*e - d - e + 1 := by
  have a : (2*d - 1) + 1 = 2*d := by omega
  have b : (2*e - 1) + 1 = 2*e := by omega
  have h : ((2*d - 1)+1) * ((2*e - 1)+1) = 4*d*e := by
    rw [a, b, show (4 : ℕ) = 2*2 by decide]
    ac_rfl
  rw [Nat.add_mul, Nat.mul_add, one_mul, mul_one] at h
  omega

/-- The cardinality bound in Theorem 1.2. The plans determine the margins,
and specifying both plans and their matrix identifies a witness uniquely.
Two different plans may have identical margins. -/
theorem term_count {ι : Type*} {n : ℕ} {S : Finset ι} {M : ι → Table d e}
    (hd : 0 < d) (he : 0 < e) (R : ι → Plan d n) (T : ι → Plan e n)
    (ht : ∀ i ∈ S, total (M i) = n)
    (hr : ∀ i ∈ S, ∀ j ∈ S, R i = R j → rows (M i) = rows (M j))
    (hc : ∀ i ∈ S, ∀ j ∈ S, T i = T j → cols (M i) = cols (M j))
    (hu : ∀ i ∈ S, ∀ j ∈ S, R i = R j → T i = T j → M i = M j → i = j) :
    S.card ≤ d.factorial * e.factorial * (n+1)^(4*d*e - d - e + 1) := by
  let r : Fin (2*d) := ⟨0, by omega⟩
  let c : Fin (2*e) := ⟨0, by omega⟩
  let F := { i : Fin (2*d) // i ≠ r } × { j : Fin (2*e) // j ≠ c }
  have hval (i : S) (p : Cell d e) : M i.val p < n+1 := by
    apply Nat.lt_succ_of_le
    exact (Finset.single_le_sum (f := M i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)).trans_eq
      (ht i.val i.property)
  let encode : S → Plan d n × Plan e n × (F → Fin (n+1)) :=
    fun i => (R i.val, T i.val, fun p => ⟨M i.val (p.1.val,p.2.val), hval i _⟩)
  have hinj : Function.Injective encode := by
    intro i j h
    obtain ⟨hR,hT,hE⟩ := (show R i.val = R j.val ∧ T i.val = T j.val ∧
        (encode i).2.2 = (encode j).2.2 from
        ⟨(Prod.mk.inj h).1, (Prod.mk.inj (Prod.mk.inj h).2).1, (Prod.mk.inj (Prod.mk.inj h).2).2⟩)
    apply Subtype.ext
    refine hu _ i.property _ j.property hR hT ?_
    refine table_ext r c (hr _ i.property _ j.property hR) (hc _ i.property _ j.property hT) ?_
    intro x y hx hy
    exact congrArg Fin.val (congrFun hE (⟨x,hx⟩,⟨y,hy⟩))
  have hcard := Fintype.card_le_of_injective encode hinj
  have hfree : Fintype.card F = (2*d-1)*(2*e-1) := by
    unfold F
    rw [Fintype.card_prod, Fintype.card_subtype_compl (· = r),
      Fintype.card_subtype_compl (· = c), Fintype.card_subtype_eq,
      Fintype.card_subtype_eq, Fintype.card_fin, Fintype.card_fin]
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_prod (Plan e n),
    Fintype.card_fun, hfree] at hcard
  simp only [Plan, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin] at hcard
  refine hcard.trans (le_of_eq ?_)
  rw [← free_exponent hd he, pow_add, pow_add]
  ac_rfl

/-! ## The specific plans and signs of equation (1.1) -/

variable {n : ℕ}

/-- Frobenius arm and leg coordinates. Monotonicity is unnecessary for
the polynomial calculation. -/
structure Coordinates (d : ℕ) where
  arm : Fin d → ℕ
  leg : Fin d → ℕ

def allowed (u : Coordinates d) (R : Plan d n) : Prop :=
  ∀ i, (R.2 i).val ≤ u.leg (R.1 i)

def margin (u : Coordinates d) (R : Plan d n) (i : Fin (2*d)) : ℕ :=
  let k : Fin d := ⟨i.val / 2, by omega⟩
  if i.val % 2 = 0 then u.arm k + u.leg (R.1 k) + 1 - (R.2 k).val
  else (R.2 k).val

def sign (u : Coordinates d) (R : Plan d n) : ℤ :=
  (Equiv.Perm.sign R.1 : ℤ) * (-1) ^ (∑ i, (u.leg (R.1 i) - (R.2 i).val))

theorem sign_abs (u : Coordinates d) (R : Plan d n) : (sign u R).natAbs = 1 := by
  rw [sign, Int.natAbs_mul, Int.units_natAbs, Int.natAbs_pow]
  simp

abbrev Witness (d e n : ℕ) := Plan d n × Plan e n × (Cell d e → Fin (n+1))

def table (x : Witness d e n) : Table d e := fun p => (x.2.2 p).val

def epsilon (u : Coordinates d) (v : Coordinates e) (x : Witness d e n) : ℤ :=
  sign u x.1 * sign v x.2.1

/-- The index set is for the formula and its counting proof. Exhaustive
filtering of all bounded tables is unnecessary for computing it. -/
noncomputable def witnesses (n : ℕ) (u : Coordinates d) (v : Coordinates e) :
    Finset (Witness d e n) := by
  classical
  exact Finset.univ.filter fun x =>
    total (table x) = n ∧ allowed u x.1 ∧ allowed v x.2.1 ∧
    rows (table x) = margin u x.1 ∧ cols (table x) = margin v x.2.1

theorem mem_witnesses {u : Coordinates d} {v : Coordinates e} {x : Witness d e n} :
    x ∈ witnesses n u v ↔
      total (table x) = n ∧ allowed u x.1 ∧ allowed v x.2.1 ∧
      rows (table x) = margin u x.1 ∧ cols (table x) = margin v x.2.1 := by
  simp only [witnesses, Finset.mem_filter, Finset.mem_univ, true_and]

theorem witnesses_card (hd : 0 < d) (he : 0 < e) (n : ℕ)
    (u : Coordinates d) (v : Coordinates e) :
    (witnesses n u v).card ≤ d.factorial * e.factorial * (n+1)^(4*d*e-d-e+1) := by
  apply term_count (M := table) hd he (fun x => x.1) (fun x => x.2.1)
  · exact fun _ hx => (mem_witnesses.mp hx).1
  · intro i hi j hj hR
    rw [(mem_witnesses.mp hi).2.2.2.1, (mem_witnesses.mp hj).2.2.2.1, hR]
  · intro i hi j hj hT
    rw [(mem_witnesses.mp hi).2.2.2.2, (mem_witnesses.mp hj).2.2.2.2, hT]
  · intro i _ j _ hR hT hM
    exact Prod.ext hR (Prod.ext hT (funext fun p => Fin.ext (congrFun hM p)))

theorem term_abs (u : Coordinates d) (v : Coordinates e) (x : Witness d e n) (a : ℕ) :
    (epsilon u v x * (binomial (table x) a : ℤ)).natAbs ≤ 2 ^ (4*d*e - 1) := by
  apply binomial_bound
  simp only [epsilon, Int.natAbs_mul, sign_abs, mul_one, le_refl]

/-- Specialization to the full set of signed terms in the manuscript. -/
theorem hook_formula {u : Coordinates d} {v : Coordinates e} {G : ℕ → ℤ}
    (he : exteriorIdentity n G (witnesses n u v) table (epsilon u v))
    {a : ℕ} (ha : a < n) :
    G a = ∑ x ∈ witnesses n u v, epsilon u v x * (binomial (table x) a : ℤ) :=
  signed_binomial (by omega) (fun _ hx => (mem_witnesses.mp hx).1) he ha

end HookLean.Hooks
