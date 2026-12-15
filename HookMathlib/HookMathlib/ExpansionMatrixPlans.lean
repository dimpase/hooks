import HookMathlib.MatrixDefs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinant expansion for the hook polynomial

The matrix formula uses one permutation and a function into `Fin (n + 1)`
to index each plan. A choice exceeding the relevant leg length contributes
zero. Interleaving a complete and an elementary factor in each row gives
the matrix formula's numbering of the margins.
-/

namespace HookLean.Young

variable {d n : ℕ}

/-- Number the two blocks of each diagonal box consecutively, starting at zero. -/
def interleave (d : ℕ) : (Fin d × Bool) ≃ Fin (2 * d) where
  toFun p := ⟨2 * p.1.val + p.2.toNat, by
    rcases p with ⟨i, b⟩
    cases b <;> simp
    omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, Hooks.mark i)
  left_inv := by
    rintro ⟨i, b⟩
    apply Prod.ext
    · apply Fin.ext
      cases b <;> simp
      omega
    · cases b <;> simp [Hooks.mark]
  right_inv := by
    intro i
    apply Fin.ext
    simp only [Hooks.mark]
    cases h : (i.val % 2 == 1) <;> simp_all <;> omega

theorem interleave_mark (i : Fin d) (b : Bool) :
    Hooks.mark (interleave d (i, b)) = b :=
  congrArg Prod.snd ((interleave d).symm_apply_apply (i, b))

theorem interleave_margin (u : Hooks.Coordinates d) (P : Hooks.Plan d n)
    (i : Fin d) (b : Bool) :
    Hooks.margin u P (interleave d (i, b)) =
      if b then (P.2 i).val else u.arm i + u.leg (P.1 i) + 1 - (P.2 i).val := by
  have hi : (⟨(interleave d (i, b)).val / 2, by omega⟩ : Fin d) = i :=
    congrArg Prod.fst ((interleave d).symm_apply_apply (i, b))
  have hb := interleave_mark i b
  unfold Hooks.mark at hb
  simp only [Hooks.margin, hi]
  split <;> split <;> first | rfl | simp_all

/-- The total of all margins is invariant under permutation and splitting
of the legs, for every allowed plan. -/
theorem sum_matrix_margin_eq (u : Hooks.Coordinates d) (P : Hooks.Plan d n)
    (hP : Hooks.allowed u P) :
    (∑ i, Hooks.margin u P i) = ∑ i, (u.arm i + u.leg i + 1) := by
  rw [← Equiv.sum_comp (interleave d), Fintype.sum_prod_type]
  have h (i : Fin d) :
      (P.2 i).val + (u.arm i + u.leg (P.1 i) + 1 - (P.2 i).val) =
        u.arm i + u.leg (P.1 i) + 1 := by
    have := hP i
    omega
  simp only [Fintype.sum_bool, interleave_margin, ↓reduceIte, Bool.false_eq_true, h,
    Finset.sum_add_distrib, Equiv.sum_comp P.1 u.leg]

variable {R : Type*} [CommRing R]

private theorem prod_interleave (u : Hooks.Coordinates d) (P : Hooks.Plan d n) (h e : ℕ → R) :
    (∏ i, if Hooks.mark i then e (Hooks.margin u P i) else h (Hooks.margin u P i)) =
      ∏ i, h (u.arm i + u.leg (P.1 i) + 1 - (P.2 i).val) * e (P.2 i).val := by
  rw [← Equiv.prod_comp (interleave d), Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Fintype.prod_bool, interleave_margin, interleave_mark, ↓reduceIte,
    Bool.false_eq_true, mul_comm]

private theorem sum_guarded {q : ℕ} (hq : q ≤ n) (f : ℕ → R) :
    (∑ k : Fin (q + 1), f k.val) =
      ∑ k : Fin (n + 1), if k.val ≤ q then f k.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range f, Fin.sum_univ_eq_sum_range
    (fun k => if k ≤ q then f k else 0), ← Finset.sum_filter]
  congr 1
  ext k
  simp
  omega

/-- The Leibniz expansion, guarded by the leg bounds, expressed in exactly
the indexing set of the matrix formula. -/
theorem det_eq_matrix_plans (u : Hooks.Coordinates d) (hn : ∀ i, u.leg i ≤ n)
    (H : ℕ → ℕ → R) (h e : ℕ → R)
    (hexp : ∀ p q, H p q = ∑ k : Fin (q + 1), (-1 : R) ^ (q - k.val) *
      (h (p + q + 1 - k.val) * e k.val)) :
    (Matrix.of fun i j => H (u.arm i) (u.leg j)).det =
      ∑ P ∈ Hooks.allowedPlans n u, (Hooks.sign u P : R) *
        ∏ i, if Hooks.mark i then e (Hooks.margin u P i) else h (Hooks.margin u P i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply', Hooks.allowedPlans, Finset.sum_filter,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hrow (i : Fin d) : H (u.arm i) (u.leg (σ i)) =
      ∑ k : Fin (n + 1), if k.val ≤ u.leg (σ i) then
        (-1 : R) ^ (u.leg (σ i) - k.val) * (h (u.arm i + u.leg (σ i) + 1 - k.val) * e k.val)
        else 0 := by
    rw [hexp]
    exact sum_guarded (hn (σ i)) (fun k => (-1 : R) ^ (u.leg (σ i) - k) *
      (h (u.arm i + u.leg (σ i) + 1 - k) * e k))
  simp only [Matrix.transpose_apply, Matrix.of_apply, hrow]
  rw [Fintype.prod_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [Finset.mem_univ, forall_const, Hooks.allowed]
  split
  · rw [prod_interleave, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    simp only [Hooks.sign, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_assoc]
  · rw [mul_zero]

end HookLean.Young
