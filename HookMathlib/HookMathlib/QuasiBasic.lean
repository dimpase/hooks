import HookMathlib.QuasiDefs
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.Ring

/-!
# Closure of eventual quasipolynomials

Take products of periods to avoid a coprimality condition. A shift
of the input changes both the residue and the polynomial argument.
-/

noncomputable section
namespace HookLean.Growth.EventuallyQP
open Polynomial

variable {f g : ℕ → ℤ}

theorem const (c : ℤ) : EventuallyQP (fun _ => c) := by
  exact ⟨0, 1, Nat.one_pos, fun _ => C (c : ℚ), fun _ _ => eval_C.symm⟩

theorem add (hf : EventuallyQP f) (hg : EventuallyQP g) :
    EventuallyQP (fun t => f t + g t) := by
  obtain ⟨T,p,hp,P,hP⟩ := hf
  obtain ⟨U,q,hq,Q,hQ⟩ := hg
  refine ⟨max T U, p*q, Nat.mul_pos hp hq, fun i => P (i%p) + Q (i%q), fun t ht => ?_⟩
  rw [Int.cast_add, eval_add, Nat.mod_mul_right_mod, Nat.mod_mul_left_mod,
    hP t ((le_max_left ..).trans ht), hQ t ((le_max_right ..).trans ht)]

theorem mul (hf : EventuallyQP f) (hg : EventuallyQP g) :
    EventuallyQP (fun t => f t * g t) := by
  obtain ⟨T,p,hp,P,hP⟩ := hf
  obtain ⟨U,q,hq,Q,hQ⟩ := hg
  refine ⟨max T U, p*q, Nat.mul_pos hp hq, fun i => P (i%p) * Q (i%q), fun t ht => ?_⟩
  rw [Int.cast_mul, eval_mul, Nat.mod_mul_right_mod, Nat.mod_mul_left_mod,
    hP t ((le_max_left ..).trans ht), hQ t ((le_max_right ..).trans ht)]

theorem sub (hf : EventuallyQP f) (hg : EventuallyQP g) :
    EventuallyQP (fun t => f t - g t) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sign (x y : ℕ) : EventuallyQP fun t => (-1 : ℤ)^(x + t*y) := by
  refine ⟨0, 2, by decide, fun i => C (((-1 : ℤ)^(x + i*y) : ℤ) : ℚ), fun t _ => ?_⟩
  dsimp only
  rw [eval_C, ← Nat.mod_add_div t 2, Nat.add_mul, Nat.mul_assoc 2, ← Nat.add_assoc,
    pow_add, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow, mul_one,
    Nat.mod_add_div]

theorem sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℤ)
    (h : ∀ i ∈ s, EventuallyQP (F i)) :
    EventuallyQP (fun t => ∑ i ∈ s, F i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem congr (hf : EventuallyQP f) (h : ∀ t, f t = g t) : EventuallyQP g :=
  funext h ▸ hf

theorem congr_tail (hf : EventuallyQP f) (T : ℕ) (h : ∀ t ≥ T, f t = g t) : EventuallyQP g := by
  obtain ⟨U,p,hp,P,hP⟩ := hf
  exact ⟨max T U,p,hp,P,fun t ht => by
    rw [← h t ((le_max_left ..).trans ht), hP t ((le_max_right ..).trans ht)]⟩

theorem shift (hf : EventuallyQP f) (s : ℕ) : EventuallyQP (fun t => f (s+t)) := by
  obtain ⟨T,p,hp,P,hP⟩ := hf
  refine ⟨T,p,hp,fun i => (P ((s+i)%p)).comp (C (s : ℚ) + X), fun t ht => ?_⟩
  dsimp only
  rw [hP (s+t) (by omega), Nat.add_mod_mod, eval_comp, eval_add, eval_C, eval_X, Nat.cast_add]

theorem of_shift (s : ℕ) (h : EventuallyQP (fun t => f (s+t))) : EventuallyQP f := by
  obtain ⟨T,p,hp,P,hP⟩ := h
  refine ⟨s+T,p,hp,fun i => (P ((i+(p*s-s))%p)).comp (X-C (s : ℚ)), fun t ht => ?_⟩
  have hs : s ≤ p*s := Nat.le_mul_of_pos_left _ hp
  have h' := hP (t-s) (by omega)
  dsimp only at h' ⊢
  rw [Nat.add_sub_of_le (show s ≤ t by omega)] at h'
  rw [Nat.mod_add_mod, show t+(p*s-s) = (t-s)+p*s by omega,
    Nat.add_mul_mod_self_left, eval_comp, eval_sub, eval_X, eval_C, h', Nat.cast_sub (by omega)]

end HookLean.Growth.EventuallyQP
