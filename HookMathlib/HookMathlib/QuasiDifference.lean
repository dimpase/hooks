import HookMathlib.QuasiPrimitive

/-!
# From a quasipolynomial difference to a quasipolynomial

Multiply the difference step by the period so a shift stays in one
residue class. The polynomial difference can then be integrated on
each class. The constant of integration is eventually periodic.
-/

noncomputable section
namespace HookLean.Growth.EventuallyQP
open Polynomial

private theorem periodic_tail {q T : ℕ} (hq : 0 < q) (H : ℕ → ℚ)
    (h : ∀ t ≥ T, H (t+q) = H t) (t : ℕ) (ht : T ≤ t) :
    H t = H (q*T + t%q) := by
  have step (a : ℕ) (ha : T ≤ a) (b : ℕ) : H (a+q*b) = H a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]
  have h₀ := Nat.le_mul_of_pos_left T hq
  rw [← step t ht T, ← step (q*T+t%q) (by omega) (t/q), Nat.add_assoc (q*T),
    Nat.mod_add_div, Nat.add_comm t]

private theorem integrate {f : ℕ → ℤ} {q T : ℕ} (hq : 0 < q)
    (P : ℕ → ℚ[X]) (h : ∀ t ≥ T, (f (t+q) : ℚ) - (f t : ℚ) = (P (t%q)).eval (t : ℚ)) :
    EventuallyQP f := by
  have hn : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  choose Q hQ using fun i => discrete_primitive hn (P i)
  let H (t : ℕ) := (f t : ℚ) - (Q (t%q)).eval (t : ℚ)
  have hp (t : ℕ) (ht : T ≤ t) : H (t+q) = H t := by
    unfold H
    have he := (h t ht).trans (hQ (t%q) (t : ℚ)).symm
    rw [Nat.add_mod_right, Nat.cast_add, sub_eq_iff_eq_add.mp he]
    ring
  refine ⟨T,q,hq,fun i => Q i + C (H (q*T+i)), fun t ht => ?_⟩
  dsimp only
  rw [eval_add, eval_C, ← periodic_tail hq H hp t ht]
  unfold H
  ring

theorem of_difference {d : ℕ} (hd : 0 < d) {f : ℕ → ℤ}
    (h : EventuallyQP (fun t => f (t+d) - f t)) : EventuallyQP f := by
  obtain ⟨T,p,hp,P,hP⟩ := h
  let R (r : ℕ) := ∑ i ∈ Finset.range p,
    (P ((r + d*i)%p)).comp (X + C (↑(d*i) : ℚ))
  apply integrate (T := T) (Nat.mul_pos hd hp) R
  intro t ht
  have he := Finset.sum_range_sub (fun i => (f (t+d*i) : ℚ)) p
  rw [Nat.mul_zero, Nat.add_zero] at he
  unfold R
  rw [← he, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := hP (t+d*i) (by omega)
  dsimp only at hi
  have hm : (t%(d*p)+d*i)%p = (t+d*i)%p := by
    rw [Nat.add_mod _ (d*i), Nat.mod_mul_left_mod, ← Nat.add_mod]
  rw [Nat.mul_succ, ← Nat.add_assoc, eval_comp, eval_add, eval_X, eval_C, hm,
    ← Nat.cast_add, ← hi, Int.cast_sub]

end HookLean.Growth.EventuallyQP
