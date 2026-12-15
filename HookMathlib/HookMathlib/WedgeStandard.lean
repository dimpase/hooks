import HookMathlib.WedgePermutation
import HookMathlib.HookFormula
import TauCeti.RepresentationTheory.Symmetric.Standard
import TauCeti.LinearAlgebra.ExteriorPower.Trace

/-!
# A hook as an exterior power of the standard representation

Split the permutation module into the trivial line and its
augmentation submodule. The reversed characteristic polynomial on
the two summands gives the recursion for the exterior characters.
Compare it with the hook Pieri identity, starting at the trivial line.
-/

noncomputable section
namespace HookLean.Young
open Equiv TauCeti Polynomial Representation

variable {n : ℕ}

abbrev stdRep (n : ℕ) := standardRepresentation ℂ (Fin n)

/-- The trivial line and the space of vectors with coordinate sum zero. -/
theorem permRep_split (hn : 0 < n) :
    Nonempty ((permRep n).Equiv ((trivial ℂ (Perm (Fin n)) ℂ).prod (stdRep n))) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply nonempty_equiv_of_character_eq
  funext g
  rw [char_prod, stdRep, char_standardRepresentation, char_trivial, Module.finrank_self,
    Nat.cast_one, add_sub_cancel]

theorem permRep_charpoly (hn : 0 < n) (g : Perm (Fin n)) :
    ((permRep n g).charpoly).reverse = (1 - X) * ((stdRep n g).charpoly).reverse := by
  obtain ⟨e⟩ := permRep_split hn
  rw [← e.toLinearEquiv.charpoly_conj, e.conj_apply_self]
  change (LinearMap.prodMap (1 : Module.End ℂ ℂ) (stdRep n g)).charpoly.reverse = _
  rw [LinearMap.charpoly_prodMap, LinearMap.charpoly_one, Module.finrank_self, pow_one,
    reverse_mul_of_domain]
  congr 1
  simpa using reverse_X_pow_sub_C 1 (1 : ℂ)

theorem permWedge_step (hn : 0 < n) (j : ℕ) (g : Perm (Fin n)) :
    ((permRep n).exteriorPower (j+1)).character g =
      ((stdRep n).exteriorPower (j+1)).character g + ((stdRep n).exteriorPower j).character g := by
  simp only [character, exteriorPower_apply, LinearMap.trace_exteriorPower_map,
    permRep_charpoly hn, sub_mul, one_mul, coeff_sub, coeff_X_mul, pow_succ]
  ring

theorem permWedge_split (hn : 0 < n) (j : ℕ) :
    Nonempty (((permRep n).exteriorPower (j+1)).Equiv
      (((stdRep n).exteriorPower (j+1)).prod ((stdRep n).exteriorPower j))) := by
  apply nonempty_equiv_of_character_eq
  funext g
  rw [char_prod, permWedge_step hn]

theorem stdWedge_character (j : ℕ) (hj : j ≤ n) (hn : 0 < n) (g : Perm (Fin n)) :
    ((stdRep n).exteriorPower j).character g = (hookTrace n j g : ℂ) := by
  induction j with
  | zero =>
    rw [← youngChar_slice_zero hn, ← permWedge_character, char_iso (stdRep n).exteriorPowerZeroEquiv,
      char_iso (permRep n).exteriorPowerZeroEquiv]
  | succ j ih =>
    have he := permWedge_step hn j g
    rw [permWedge_character, youngChar_slice_step hj, Int.cast_add, ih (by omega)] at he
    exact add_right_cancel he.symm

/-- The Specht module of the hook of leg length j. -/
theorem stdWedge_specht {j : ℕ} (hj : j < n) :
    Nonempty (((stdRep n).exteriorPower j).Equiv (spechtModuleℂ (hookPartition n j hj)).ρ) := by
  apply nonempty_equiv_of_character_eq
  funext g
  rw [stdWedge_character j hj.le (by omega), hookTrace, dite_eq_left hj, FDRep.character_ρ,
    character_spechtModuleℂ_intCast]

end HookLean.Young
