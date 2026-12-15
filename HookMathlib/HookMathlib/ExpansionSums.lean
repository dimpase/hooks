import HookLean.Paired
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Fintype.BigOperators

/-!
# Distributing the three character expansions

The outer plan sums are lists and retain multiplicities. The inner sum over
group elements is a finite sum, so it can be evaluated independently for each
triple of plans.
-/

namespace HookLean.Young

open Paired

private theorem sum_mul_sum_pairs {A B : Type} (xs : List A) (ys : List B)
    (f : A → ℤ) (g : B → ℤ) :
    (xs.map f).sum * (ys.map g).sum =
      ((pairs xs ys).map fun p => f p.1 * g p.2).sum := by
  induction xs with
  | nil => simp [pairs]
  | cons x xs ih =>
    unfold pairs at *
    simp only [List.map_cons, List.sum_cons, add_mul, ih, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map, Function.comp_def, List.sum_map_mul_left]

variable {G : Type*} [Fintype G]

private theorem sum_list_comm {A : Type} (xs : List A) (f : A → G → ℤ) :
    ∑ g, (xs.map fun x => f x g).sum = (xs.map fun x => ∑ g, f x g).sum := by
  induction xs <;> simp [*, Finset.sum_add_distrib]

/-- Group sum of a triple product, with all three signed plan lists expanded. -/
theorem sum_plans_mul (a b c : Axis) (x y z : Axis → G → ℤ) :
    ∑ g, ((plans a).map fun p => (-1 : ℤ) ^ p.1 * x p.2 g).sum *
      ((plans b).map fun p => (-1 : ℤ) ^ p.1 * y p.2 g).sum *
      ((plans c).map fun p => (-1 : ℤ) ^ p.1 * z p.2 g).sum =
    sumPlans a b c (fun a' b' c' => ∑ g, x a' g * y b' g * z c' g) := by
  let ps := pairs (plans a) (pairs (plans b) (plans c))
  let F := fun (p : (ℕ × Axis) × (ℕ × Axis) × (ℕ × Axis)) (g : G) =>
    (-1 : ℤ) ^ (p.1.1 + p.2.1.1 + p.2.2.1) * (x p.1.2 g * y p.2.1.2 g * z p.2.2.2 g)
  calc
    _ = ∑ g, (ps.map fun p => F p g).sum := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [mul_assoc, sum_mul_sum_pairs (plans b), sum_mul_sum_pairs]
      apply congrArg List.sum
      apply List.map_congr_left
      intro p _
      dsimp only [F]
      rw [pow_add, pow_add]
      ac_rfl
    _ = _ := by
      rw [sum_list_comm ps F]
      simp only [F, ps, sumPlans, ← Finset.mul_sum]

/-- Sums over independent margin choices can be interchanged with the group
sum. In particular the three hook signs factor out of that sum. -/
theorem sum_choices_mul {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (s : I → ℤ) (t : J → ℤ) (u : K → ℤ)
    (x : I → G → ℤ) (y : J → G → ℤ) (z : K → G → ℤ) :
    ∑ g, (∑ i, s i * x i g) * (∑ j, t j * y j g) * (∑ k, u k * z k g) =
      ∑ i, ∑ j, ∑ k, s i * t j * u k * ∑ g, x i g * y j g * z k g := by
  calc
    _ = ∑ g, ∑ i, ∑ j, ∑ k, s i * t j * u k * (x i g * y j g * z k g) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ac_rfl
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- It suffices to compare the summands on axes of the required total size. -/
theorem sumPlans_congr {a b c : Axis} {n : ℕ} (ha : size a = n) (hb : size b = n)
    (hc : size c = n) {F H : Axis → Axis → Axis → ℤ}
    (h : ∀ i j k, size i = n → size j = n → size k = n → F i j k = H i j k) :
    sumPlans a b c F = sumPlans a b c H := by
  unfold sumPlans
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨x, hx, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨yz, hyz, rfl⟩ := List.mem_map.mp hp
  obtain ⟨y, hy, hyz⟩ := List.mem_flatMap.mp hyz
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hyz
  exact congrArg (_ * ·) (h _ _ _ ((plan_size hx).trans ha)
    ((plan_size hy).trans hb) ((plan_size hz).trans hc))

theorem sumPlans_mul_left (a b c : Axis) (r : ℤ) (F : Axis → Axis → Axis → ℤ) :
    sumPlans a b c (fun i j k => r * F i j k) = r * sumPlans a b c F := by
  unfold sumPlans
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  exact mul_left_comm _ _ _

end HookLean.Young
