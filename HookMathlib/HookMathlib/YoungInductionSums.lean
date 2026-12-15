import HookMathlib.YoungInduction
import HookMathlib.SignedCount

/-!
# The character sums with induced modules

Each choice of margins gives a one-dimensional character on a Young
subgroup. Here we write both sums in terms of the traces on the induced
modules themselves. The order and multiplicities of the terms are those
of the executable list of plans.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv

variable {n : ℕ} (K : Type*) [Field K]

/-- The induced module for a single term of a signed character expansion. -/
def planModule {a : Axis} (ha : size a = n) (p : {p // p ∈ plans a}) (i : Choice p.val.2) :
    FDRep K (Perm (Fin n)) :=
  signedYoung K Prod.snd (coloringOfSum (margin p.val.2 i)
    ((sum_margin p.val.2 i).trans ((plan_size p.property).trans ha)))

theorem expansion_induced {a : Axis} (ha : size a = n) (g : Perm (Fin n)) :
    (expansion a g : K) =
      ((plans a).attach.map fun p => (-1 : K) ^ p.val.1 *
        ∑ i : Choice p.val.2, (hookSign p.val.2 i : K) *
          (planModule K ha p i).character g).sum := by
  simp only [planModule, signedYoung_character, expansion, hookExpansion, Int.cast_list_sum,
    List.map_map, Function.comp_def, Int.cast_mul, Int.cast_sum, Int.cast_pow, Int.cast_neg,
    Int.cast_one]
  exact congrArg List.sum List.attach_map_val.symm

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [DecidableEq J] [DecidableEq L] {r : I → ℕ} {v : J → ℕ} {w : L → ℕ}

/-- The triple character identity for the actual signed Young modules. -/
theorem signedYoung_orbit_count (s : I → Bool) (t : J → Bool) (u : L → Bool)
    (x : Coloring n r) (y : Coloring n v) (z : Coloring n w) :
    (∑ g, (signedYoung K s x).character g * (signedYoung K t y).character g *
      (signedYoung K u z).character g) =
      (n.factorial : K) * (count n s t u r v w : K) := by
  have hr : ∑ i, r i = n := by
    have h := Fintype.card_congr (sigmaFiberEquiv x.val)
    simpa [Fintype.card_sigma, x.property] using h
  have h := congrArg (Int.cast : ℤ → K) (signed_orbit_count n s t u r v w hr)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, signedYoung_character] using h

end HookLean.Young
