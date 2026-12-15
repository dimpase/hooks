import HookMathlib.OrbitEquiv
import Mathlib.GroupTheory.Perm.Support.Finset.Card

/-!
# Signs on stabilizers of ordered block partitions

The sign of a color-preserving transposition depends only on its color.
This suffices to multiply weights under a common refinement of two
colorings, and to cancel the sum whenever a sign block is oversized.
-/

noncomputable section
namespace HookLean.Young

open Equiv
variable {I J : Type} {n : ℕ}

private theorem fixes_swap {f : Fin n → I} {a b : Fin n} (h : f a = f b) :
    ∀ x, f (swap a b x) = f x := by
  intro x
  by_cases ha : x = a
  · rw [ha, swap_apply_left, h]
  by_cases hb : x = b
  · rw [hb, swap_apply_right, h]
  rw [swap_apply_of_ne_of_ne ha hb]

/-- Every color-preserving permutation factors into transpositions
of pairs of points of the same color. -/
private theorem fixing_induction {f : Fin n → I} {P : Perm (Fin n) → Prop}
    (g : Perm (Fin n)) (hg : ∀ x, f (g x) = f x) (one : P 1)
    (step : ∀ a b, a ≠ b → f a = f b → ∀ h, P h → P (swap a b * h)) :
    P g := by
  by_cases h : g = 1
  · rw [h]; exact one
  obtain ⟨a, ha⟩ := not_forall.mp (mt Perm.ext_iff.mpr h)
  have hne : a ≠ g a := Ne.symm ha
  have he : f a = f (g a) := (hg a).symm
  have hf : ∀ x, f ((swap a (g a) * g) x) = f x :=
    fun x => (fixes_swap he (g x)).trans (hg x)
  have ih := fixing_induction (swap a (g a) * g) hf one step
  simpa only [swap_mul_self_mul] using step a (g a) hne he _ ih
termination_by g.support.card
decreasing_by exact Perm.card_support_swap_mul hne.symm

variable [Fintype I] [DecidableEq I]

@[simp]
theorem weight_one (f : Fin n → I) (s : I → Bool) : weight f s 1 = 1 := by
  have h (i : I) : fiberPerm f 1 (fun _ => rfl) i = 1 := by
    apply Equiv.ext
    intro x
    rfl
  simp [weight, h]

/-- Multiplication on the left by a stabilizer element. -/
theorem weight_mul (f : Fin n → I) (s : I → Bool) (g h : Perm (Fin n))
    (hg : ∀ x, f (g x) = f x) :
    weight f s (g * h) = weight f s g * weight f s h := by
  have hfix : (∀ x, f ((g * h) x) = f x) ↔ ∀ x, f (h x) = f x := by
    simp only [Perm.mul_apply, hg]
  unfold weight
  rw [dite_eq_left hg]
  by_cases hh : ∀ x, f (h x) = f x
  · rw [dite_eq_left hh, dite_eq_left (hfix.mpr hh), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hp : fiberPerm f (g * h) (hfix.mpr hh) i =
        fiberPerm f g hg i * fiberPerm f h hh i := by
      apply Equiv.ext
      intro x
      rfl
    rw [hp, Perm.sign_mul]
    split <;> simp
  · rw [dite_eq_right hh, dite_eq_right (mt hfix.mp hh), mul_zero]

theorem weight_swap (f : Fin n → I) (s : I → Bool) {a b : Fin n}
    (hab : a ≠ b) (he : f a = f b) :
    weight f s (swap a b) = if s (f a) then -1 else 1 := by
  rw [weight, dite_eq_left (fixes_swap he), Finset.prod_eq_single_of_mem (f a) (Finset.mem_univ _)]
  · have hs : Perm.sign (fiberPerm f (swap a b) (fixes_swap he) (f a)) =
        Perm.sign (swap a b) := by
      apply Perm.sign_subtypePerm
      intro x hx
      by_cases h : x = a
      · exact congrArg f h
      have hb : x = b := by
        by_contra hb
        exact hx (swap_apply_of_ne_of_ne h hb)
      exact (congrArg f hb).trans he.symm
    simp [hs, Perm.sign_swap hab]
  · intro i _ hi
    have hp : fiberPerm f (swap a b) (fixes_swap he) i = 1 := by
      apply Equiv.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      exact swap_apply_of_ne_of_ne
        (fun e => hi (hx.symm.trans (congrArg f e)))
        (fun e => hi (hx.symm.trans ((congrArg f e).trans he.symm)))
    simp [hp]

variable [Fintype J] [DecidableEq J]

/-- Under common refinement the block signs combine by exclusive or. -/
theorem weight_prod (f : Fin n → I) (h : Fin n → J) (s : I → Bool) (t : J → Bool)
    (g : Perm (Fin n)) :
    weight (fun x => (f x, h x)) (fun i => s i.1 ^^ t i.2) g =
      weight f s g * weight h t g := by
  by_cases hg : ∀ x, (f (g x), h (g x)) = (f x, h x)
  · refine fixing_induction (f := fun x => (f x, h x))
      (P := fun p => weight (fun x => (f x, h x)) (fun i => s i.1 ^^ t i.2) p =
        weight f s p * weight h t p) g hg (by simp) ?_
    intro a b hab he p ih
    have hf : f a = f b := congrArg Prod.fst he
    have hh : h a = h b := congrArg Prod.snd he
    rw [weight_mul _ _ _ _ (fixes_swap he), weight_mul f _ _ _ (fixes_swap hf),
      weight_mul h _ _ _ (fixes_swap hh), weight_swap _ _ hab he,
      weight_swap _ _ hab hf, weight_swap _ _ hab hh, ih]
    cases s (f a) <;> cases t (h a) <;> simp
  · rw [weight, dite_eq_right hg]
    by_cases hf : ∀ x, f (g x) = f x
    · have hh : ¬∀ x, h (g x) = h x := fun hh => hg fun x => Prod.ext (hf x) (hh x)
      rw [show weight h t g = 0 by rw [weight, dite_eq_right hh], mul_zero]
    · rw [show weight f s g = 0 by rw [weight, dite_eq_right hf], zero_mul]

/-- A transposition in an oversized sign block reverses the weight. -/
theorem sum_weight_bad (f : Fin n → I) (s : I → Bool) (i : I)
    (hs : s i = true) (hi : 1 < Fintype.card (Fiber f i)) :
    ∑ g : Perm (Fin n), weight f s g = 0 := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hne⟩ := Fintype.one_lt_card_iff.mp hi
  have he : f a = f b := ha.trans hb.symm
  have hw : weight f s (swap a b) = -1 := by
    rw [weight_swap f s (fun e => hne (Subtype.ext e)) he, ha, hs, ite_eq_left rfl]
  have hneg : (∑ g : Perm (Fin n), weight f s g) = -∑ g : Perm (Fin n), weight f s g := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.mulLeft (swap a b)) _ _ fun g => ?_
    change weight f s g = -weight f s (swap a b * g)
    rw [weight_mul f s _ _ (fixes_swap he), hw, neg_one_mul, neg_neg]
  omega

/-- When the sign blocks are singletons or empty the whole stabilizer
contributes with positive sign. -/
theorem sum_weight_good (f : Fin n → I) (s : I → Bool)
    (hs : ∀ i, s i = true → Fintype.card (Fiber f i) ≤ 1) :
    ∑ g : Perm (Fin n), weight f s g =
      ((∏ i, (Fintype.card (Fiber f i)).factorial : ℕ) : ℤ) := by
  have hw (g : Perm (Fin n)) :
      weight f s g = if ∀ x, f (g x) = f x then 1 else 0 := by
    by_cases hg : ∀ x, f (g x) = f x
    · rw [ite_eq_left hg, weight, dite_eq_left hg]
      refine Finset.prod_eq_one fun i _ => ?_
      split
      · rename_i hi
        have he : fiberPerm f g hg i = 1 :=
          Equiv.ext fun _ => Fintype.card_le_one_iff.mp (hs i hi) _ _
        rw [he, Perm.sign_one, Units.val_one]
      · rfl
    · rw [ite_eq_right hg, weight, dite_eq_right hg]
  simp_rw [hw]
  rw [Finset.sum_boole, ← Fintype.card_subtype, card_stabilizer]

/-- A signed version of the one-orbit case of Burnside's lemma. -/
theorem signed_burnside (n : ℕ) (s : I → Bool) (r : I → ℕ) (hr : ∑ i, r i = n) :
    (∑ g : Perm (Fin n), youngChar s r g) =
      if ∀ i, s i = true → r i ≤ 1 then (n.factorial : ℤ) else 0 := by
  unfold youngChar
  rw [Finset.sum_comm]
  split
  · rename_i h
    have hsum (f : Coloring n r) : ∑ g : Perm (Fin n), weight f.val s g =
        ((∏ i, (r i).factorial : ℕ) : ℤ) := by
      rw [sum_weight_good f.val s (by simpa only [f.property] using h)]
      simp only [f.property]
    simp_rw [hsum]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.cast_mul, card_coloring_mul n r hr]
  · rename_i h
    obtain ⟨i, hi⟩ := not_forall.mp h
    obtain ⟨hs, hh⟩ := not_imp.mp hi
    refine Finset.sum_eq_zero fun f _ => sum_weight_bad f.val s i hs ?_
    rw [f.property]
    exact Nat.lt_of_not_ge hh

end HookLean.Young
