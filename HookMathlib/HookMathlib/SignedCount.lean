import HookMathlib.Arrays
import HookMathlib.ExpansionPlans
import HookMathlib.ExpansionSums
import HookMathlib.Orbit

/-!
# From three signed character expansions to the array sum

Both determinant signs and hook signs occur here. The sums over plans
are list sums, so repeated terms retain their multiplicities. The array
count for a fixed triple of plans is independent of the carry algorithm.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv

/-- The product of the hook expansions for one permuted axis. -/
def hookExpansion {n : ℕ} (a : Axis) (g : Perm (Fin n)) : ℤ :=
  ∑ i : Choice a, hookSign a i * youngChar Prod.snd (margin a i) g

/-- The signed Young character sum before identifying it with a Specht character. -/
def expansion (a : Axis) {n : ℕ} (g : Perm (Fin n)) : ℤ :=
  ((plans a).map fun p => (-1 : ℤ) ^ p.1 * hookExpansion p.2 g).sum

/-- Sum over all three lists of margins for fixed leg permutations. -/
def arrayTerm (n : ℕ) (a b c : Axis) : ℤ :=
  ∑ i : Choice a, ∑ j : Choice b, ∑ k : Choice c,
    hookSign a i * hookSign b j * hookSign c k *
      (count n Prod.snd Prod.snd Prod.snd (margin a i) (margin b j) (margin c k) : ℤ)

/-- The right hand side of Proposition 3.1. -/
def arraySum (a b c : Axis) (n : ℕ) : ℤ := sumPlans a b c (arrayTerm n)

variable {n : ℕ} {a b c : Axis}

theorem sum_hookExpansion (ha : size a = n) (b c : Axis) :
    (∑ g : Perm (Fin n), hookExpansion a g * hookExpansion b g * hookExpansion c g) =
      (n.factorial : ℤ) * arrayTerm n a b c := by
  unfold hookExpansion arrayTerm
  rw [sum_choices_mul (hookSign a) (hookSign b) (hookSign c)
    (fun i => youngChar Prod.snd (margin a i) (n := n))
    (fun j => youngChar Prod.snd (margin b j) (n := n))
    (fun k => youngChar Prod.snd (margin c k) (n := n))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, signed_orbit_count n Prod.snd Prod.snd Prod.snd (margin a i) (margin b j) (margin c k)
    ((sum_margin a i).trans ha), mul_left_comm]

/-- The group average of the three expansions counts signed arrays. -/
theorem sum_expansion (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    (∑ g : Perm (Fin n), expansion a g * expansion b g * expansion c g) =
      (n.factorial : ℤ) * arraySum a b c n := by
  unfold expansion arraySum
  rw [sum_plans_mul (G := Perm (Fin n)) a b c hookExpansion hookExpansion hookExpansion,
    ← sumPlans_mul_left]
  exact sumPlans_congr ha hb hc fun _ y z hx _ _ => sum_hookExpansion hx y z

/-- The executable carry formula computes the full signed array sum. -/
theorem signedFormula_arraySum (hn : n ≠ 0) (ha : size a = n) (hb : size b = n)
    (hc : size c = n) : signedFormula a b c n = arraySum a b c n :=
  sumPlans_congr ha hb hc fun x y z hx hy hz => contribution_eq x y z n hn hx hy hz

end HookLean.Young
