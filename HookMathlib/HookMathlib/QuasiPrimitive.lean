import HookMathlib.QuasiBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing along an arithmetic progression

For every nonzero rational step, a rational polynomial has a polynomial
discrete primitive. The binomial theorem makes the construction triangular.
-/

noncomputable section
namespace HookLean.Growth
open Polynomial

private def SummablePoly (h : ℚ) (f : ℚ → ℚ) : Prop :=
  ∃ P : ℚ[X], ∀ x : ℚ, P.eval (x+h) - P.eval x = f x

variable {h : ℚ} {f g : ℚ → ℚ}

private theorem SummablePoly.add (hf : SummablePoly h f) (hg : SummablePoly h g) :
    SummablePoly h (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P+Q, fun x => ?_⟩
  dsimp only
  rw [eval_add, eval_add, ← hP x, ← hQ x]
  ring

private theorem SummablePoly.sub (hf : SummablePoly h f) (hg : SummablePoly h g) :
    SummablePoly h (fun x => f x - g x) := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨Q,hQ⟩ := hg
  refine ⟨P-Q, fun x => ?_⟩
  dsimp only
  rw [eval_sub, eval_sub, ← hP x, ← hQ x]
  ring

private theorem SummablePoly.scale (hf : SummablePoly h f) (c : ℚ) :
    SummablePoly h (fun x => c * f x) := by
  obtain ⟨P,hP⟩ := hf
  refine ⟨C c * P, fun x => ?_⟩
  dsimp only
  rw [eval_mul, eval_mul, eval_C, eval_C, ← hP x, mul_sub]

private theorem SummablePoly.sum (s : Finset ℕ) (F : ℕ → ℚ → ℚ)
    (hF : ∀ i ∈ s, SummablePoly h (F i)) : SummablePoly h (fun x => ∑ i ∈ s, F i x) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self ..)).add (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem summable_power (hh : h ≠ 0) (n : ℕ) : SummablePoly h (fun x => x^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let F (i : ℕ) (x : ℚ) := (h^(n+1-i) * ((n+1).choose i : ℚ)) * x^i
    have low : SummablePoly h (fun x => ∑ i ∈ Finset.range n, F i x) :=
      SummablePoly.sum _ _ (fun i hi => (ih i (Finset.mem_range.mp hi)).scale _)
    have full : SummablePoly h (fun x => (x+h)^(n+1) - x^(n+1)) :=
      ⟨X^(n+1), by simp⟩
    let c := h * ((n+1 : ℕ) : ℚ)
    have hc : c ≠ 0 := mul_ne_zero hh (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
    have hbin (x : ℚ) : (x+h)^(n+1)-x^(n+1) - (∑ i ∈ Finset.range n, F i x) = c*x^n := by
      have he : (x+h)^(n+1) = ∑ i ∈ Finset.range (n+1+1), F i x := by
        rw [add_pow]
        exact Finset.sum_congr rfl fun _ _ => by unfold F; ac_rfl
      rw [he, Finset.sum_range_succ, Finset.sum_range_succ]
      have hn : F n x = c*x^n := by simp [F,c]
      have hl : F (n+1) x = x^(n+1) := by simp [F]
      rw [hn,hl]
      ring
    simpa only [hbin, inv_mul_cancel_left₀ hc] using (full.sub low).scale c⁻¹

theorem discrete_primitive (hh : h ≠ 0) (P : ℚ[X]) :
    ∃ Q : ℚ[X], ∀ x : ℚ, Q.eval (x+h) - Q.eval x = P.eval x := by
  change SummablePoly h (fun x => P.eval x)
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n a => simpa only [eval_monomial] using (summable_power hh n).scale a

end HookLean.Growth
