import HookMathlib.FlowSeriesProduct

/-!
# Coefficients of the flow series

Use the finite antidiagonal in the power series product rule to enumerate
all matrices of a given total degree. Each directed edge contributes a
single Laurent monomial or zero. Their product records the divergence,
so extracting a Laurent coefficient counts exactly the requested flows.
-/

noncomputable section
namespace HookLean.Young.FlowSeries
open PowerSeries Finset

variable {r : ℕ}

/-- The two local constraints on an edge multiplicity. -/
def allowed (e : Edge r) (n : ℕ) : Prop :=
  (e.1.1 = e.2.1 → n ≤ 1) ∧ (e.1 = e.2 → e.1.1 = false → e.1.2.val = 0 → n = 0)

instance (e : Edge r) (n : ℕ) : Decidable (allowed e n) := by
  unfold allowed
  infer_instance

theorem coeff_factor (e : Edge r) (n : ℕ) :
    coeff n (factor e) = if allowed e n then ratio e ^ n else 0 := by
  by_cases hd : e.1 = e.2 ∧ e.1.1 = false ∧ e.1.2.val = 0
  · have he : allowed e n ↔ n = 0 :=
      ⟨fun h => h.2 hd.1 hd.2.1 hd.2.2, by rintro rfl; exact ⟨by simp,by simp⟩⟩
    rw [factor, ite_eq_left hd, coeff_one]
    simp only [he]
    split
    · subst n; rw [pow_zero]
    · rfl
  · have ha : e.1 = e.2 → e.1.1 = false → e.1.2.val = 0 → n = 0 :=
      fun h₁ h₂ h₃ => (hd ⟨h₁,h₂,h₃⟩).elim
    rw [factor, ite_eq_right hd]
    by_cases hs : e.1.1 = e.2.1
    · have he : allowed e n ↔ n ≤ 1 := ⟨fun h => h.1 hs,fun h => ⟨fun _ => h,ha⟩⟩
      rw [ite_eq_left hs, map_add, coeff_one, arrow, coeff_C_mul, coeff_X]
      simp only [he]
      rcases (show n = 0 ∨ n = 1 ∨ 1 < n by omega) with rfl | rfl | h
      · simp
      · simp
      · simp [show n ≠ 0 by omega, show n ≠ 1 by omega, not_le.mpr h]
    · rw [ite_eq_right hs, coeff_geometric, ite_eq_left (show allowed e n from
        ⟨fun he => (hs he).elim,ha⟩)]

/-- The exponent vector of the Laurent monomial for a choice of all edges. -/
def excess (M : Edge r → ℕ) (p : Side r) : ℤ :=
  (rowSum M p : ℤ) - colSum M p

theorem sum_direction (M : Edge r → ℕ) : ∑ e, M e • direction e = excess M := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, direction, nsmul_eq_mul, mul_sub, mul_ite,
    mul_one, mul_zero, sum_sub_distrib]
  rw [Fintype.sum_prod_type]
  simp [excess, rowSum, colSum]
  rw [Fintype.sum_prod_type]
  simp

theorem ratio_prod (M : Edge r → ℕ) :
    ∏ e, ratio e ^ M e = AddMonoidAlgebra.single (excess M) (1 : ℤ) := by
  simp only [ratio, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, sum_direction,
    one_pow, prod_const_one]

private theorem term_coeff (M : Edge r → ℕ) (δ : Side r → ℤ) :
    (∏ e, coeff (M e) (factor e)).coeff δ =
      if (∀ e, allowed e (M e)) ∧ excess M = δ then 1 else 0 := by
  by_cases hg : ∀ e, allowed e (M e)
  · have he : (∏ e, coeff (M e) (factor e)) = ∏ e, ratio e ^ M e :=
      prod_congr rfl fun e _ => by rw [coeff_factor, ite_eq_left (hg e)]
    rw [he, ratio_prod, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp only [hg, implies_true, true_and]
  · obtain ⟨e,he⟩ := not_forall.mp hg
    have hz : coeff (M e) (factor e) = 0 := by rw [coeff_factor, ite_eq_right he]
    rw [prod_eq_zero (mem_univ e) hz, ite_eq_right (fun h => hg h.1)]
    rfl

def choices (j : ℕ) (δ : Side r → ℤ) : Finset (Edge r →₀ ℕ) :=
  (univ.finsuppAntidiag j).filter fun M => (∀ e, allowed e (M e)) ∧ excess M = δ

/-- The surviving summands of the product rule are in bijection with
the flow matrices, with the missing diagonal enforced. -/
def choicesEquiv (j : ℕ) (δ : Side r → ℤ) : ↥(choices j δ) ≃ Flow r j δ := by
  refine Equiv.subtypeEquiv Finsupp.equivFunOnFinite fun M => ?_
  rw [choices, mem_filter, mem_finsuppAntidiag]
  change ((∑ e, M e) = j ∧ M.support ⊆ univ) ∧ _ ↔
    IsFlow j δ M ∧ ∀ p : Side r, p.1 = false → p.2.val = 0 → M (p,p) = 0
  rw [Fintype.sum_prod_type]
  constructor
  · rintro ⟨⟨ht,_⟩,hcap,he⟩
    exact ⟨⟨ht,fun p => congrFun he p,fun p q => (hcap (p,q)).1⟩,
      fun p => (hcap (p,p)).2 rfl⟩
  · rintro ⟨h,hzero⟩
    refine ⟨⟨h.total,subset_univ _⟩,?_,funext h.div⟩
    rintro ⟨p,q⟩
    exact ⟨h.cap p q,by rintro (he : p = q); subst q; exact hzero p⟩

/-- Every coefficient of the full series equals the cardinality of the
corresponding set of flows, including the empty rank and degree cases. -/
theorem extract_phi (j : ℕ) (δ : Side r → ℤ) :
    extract j δ (phi r) = Nat.card (Flow r j δ) := by
  rw [extract, phi_eq_prod, coeff_prod, AddMonoidAlgebra.coeff_sum, sum_apply',
    ← Nat.card_congr (choicesEquiv j δ), Nat.card_eq_fintype_card, Fintype.card_coe]
  simp_rw [term_coeff]
  rw [choices, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

end HookLean.Young.FlowSeries
