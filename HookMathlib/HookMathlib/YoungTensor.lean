import HookMathlib.YoungMatrix
import HookMathlib.YoungInductionSums
import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.CharacterTable.Determined
import Mathlib.LinearAlgebra.DirectSum.Finite

/-!
# Tensor products of signed Young modules

The intersection identities give actual decompositions in characteristic
zero, by character determination. The summands are induced from the
individual cells. They include all matrices or arrays with the required
margins, even those whose signed stabilizers have no invariants.
-/

noncomputable section
namespace HookLean.Young
open Equiv Representation
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {n : ℕ} {r : I → ℕ} {v : J → ℕ} {w : K → ℕ}
  (E : Type*) [Field E] [CharZero E]
  (s : I → Bool) (t : J → Bool) (u : K → Bool)
  (f : Coloring n r) (g : Coloring n v) (h : Coloring n w)

/-- The two-module decomposition of Section 2.3. -/
theorem signedYoung_tensor :
    Nonempty ((tprod (signedYoung E s f).ρ (signedYoung E t g).ρ).Equiv
      (directSum fun M : Intersections n r v =>
        (signedYoung E (fun p : I × J => s p.1 ^^ t p.2)
          (coloringOfSum _ (matrix_total M (coloring_total f)))).ρ)) := by
  apply nonempty_equiv_of_character_eq
  funext a
  rw [char_tensor, Pi.mul_apply, char_directSum]
  simpa only [FDRep.character_ρ, signedYoung_character, Int.cast_mul, Int.cast_sum] using
    congrArg (Int.cast : ℤ → E) (youngChar_pair s t r v a)

/-- The corresponding decomposition before taking invariants in
Proposition 3.1. No general tensor product theorem is required. -/
theorem signedYoung_triple_tensor :
    Nonempty ((tprod (tprod (signedYoung E s f).ρ (signedYoung E t g).ρ)
      (signedYoung E u h).ρ).Equiv
      (directSum fun x : {x : I × J × K → Fin (n+1) // HasMargins r v w x} =>
        (signedYoung E (jointSign s t u)
          (coloringOfSum _ (total_of_margins r v w (coloring_total f) x.val x.property))).ρ)) := by
  apply nonempty_equiv_of_character_eq
  funext a
  rw [char_tensor, char_tensor, Pi.mul_apply, Pi.mul_apply, char_directSum]
  simpa only [FDRep.character_ρ, signedYoung_character, Int.cast_mul, Int.cast_sum] using
    congrArg (Int.cast : ℤ → E) (youngChar_refine s t u r v w a)

end HookLean.Young
