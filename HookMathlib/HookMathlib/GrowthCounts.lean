import HookMathlib.GrowthFiber
import HookMathlib.GrowthPlans
import HookMathlib.QuasiFiber

/-!
# Signed counts on an affine family of axes

Each of the finitely many determinant terms has one fixed coefficient
matrix. Both kinds of right hand side are affine, including the slack
equations. The sign of the marked cells is part of the weighted fiber,
while the remaining phase is periodic with period dividing two.
-/

noncomputable section
namespace HookLean.Growth
open Carry Paired Young.Arrays

variable (p q r : Path)

private def intercept : Vec (2*(p.length+q.length+r.length)) := fun i =>
  let x := (p ++ q ++ r).getD (i.val / 2) ((0,0),(0,0))
  if i.val % 2 = 0 then x.1.1 + x.2.1 + 1 else x.2.1

private def slope : Vec (2*(p.length+q.length+r.length)) := fun i =>
  let x := (p ++ q ++ r).getD (i.val / 2) ((0,0),(0,0))
  if i.val % 2 = 0 then x.1.2 + x.2.2 else x.2.2

private theorem rowValue_eval (t : ℕ) (i : Fin (2*(p.length+q.length+r.length))) :
    rowValue (eval p t) (eval q t) (eval r t) i.val =
      intercept p q r i + t * slope p q r i := by
  simp only [rowValue, eval, ← List.map_append, intercept, slope, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases (p ++ q ++ r)[i.val / 2]? <;> simp only [Option.map_none, Option.map_some,
    Option.getD_none, Option.getD_some] <;> split <;> simp only [Nat.mul_add, Nat.mul_zero]
  omega

theorem phase_eval (t : ℕ) :
    phase (eval p t) (eval q t) (eval r t) =
      (-1 : ℤ) ^ (((p++q++r).map fun x => x.2.1).sum +
        t * ((p++q++r).map fun x => x.2.2).sum) := by
  simp only [phase, eval, ← List.map_append, List.map_map, Function.comp_def,
    List.sum_map_add, List.sum_map_mul_left]

theorem phase_qp :
    EventuallyQP (fun t => phase (eval p t) (eval q t) (eval r t)) := by
  simp only [phase_eval]
  exact EventuallyQP.sign _ _

private theorem list_sum_qp {I : Type} (xs : List I) (f : I → ℕ → ℤ)
    (h : ∀ x ∈ xs, EventuallyQP (f x)) :
    EventuallyQP (fun t => (xs.map fun x => f x t).sum) := by
  induction xs with
  | nil => exact EventuallyQP.const 0
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h x List.mem_cons_self).add (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

variable (n : ℕ → ℕ)
  (hp : ∀ t, size (eval p t) = n t)
  (hq : ∀ t, size (eval q t) = n t)
  (hr : ∀ t, size (eval r t) = n t)

include hp hq hr

theorem contribution_qp :
    EventuallyQP (fun t => contribution (eval p t) (eval q t) (eval r t) (n t)) := by
  have hc := fiber_qp (@column p.length q.length r.length) (intercept p q r) (slope p q r)
    (finite_columns _ _)
  refine ((phase_qp p q r).mul hc).congr fun t => ?_
  exact (contribution_fiber _ _ _ (by simp only [eval, List.length_map])
    (by simp only [eval, List.length_map]) (by simp only [eval, List.length_map])
    (hp t) (hq t) (hr t) _ _ t (rowValue_eval p q r t)).symm

theorem signedFormula_qp :
    EventuallyQP (fun t => signedFormula (eval p t) (eval q t) (eval r t) (n t)) := by
  simp only [signedFormula_eval]
  apply list_sum_qp (rayTriples p q r) (fun x t =>
    (-1 : ℤ) ^ (x.1.1 + x.2.1.1 + x.2.2.1) *
      contribution (eval x.1.2 t) (eval x.2.1.2 t) (eval x.2.2.2 t) (n t))
  intro x hx
  obtain ⟨ha,hb,hc⟩ := mem_rayTriples hx
  exact (EventuallyQP.const _).mul (contribution_qp _ _ _ n
    (fun t => (eval_plan_size ha t).trans (hp t))
    (fun t => (eval_plan_size hb t).trans (hq t))
    (fun t => (eval_plan_size hc t).trans (hr t)))

end HookLean.Growth
