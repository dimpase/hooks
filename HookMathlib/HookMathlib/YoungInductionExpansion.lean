import HookMathlib.YoungInductionSums
import HookMathlib.SpechtExpansion

/-!
# The signed Specht expansion by traces of induced representations

Each summand on the right is a trace on an actual induced module. The
two signs come from the determinant and the alternating hook expansion.
-/

noncomputable section
namespace HookLean.Young
open Paired Equiv TauCeti

variable {n : ℕ}

/-- The complex Specht character as a signed sum of induced characters. -/
theorem specht_induced_expansion (μ : Nat.Partition n) (g : Perm (Fin n)) :
    (spechtModuleℂ μ).character g =
      ((plans (axis μ)).attach.map fun p => (-1 : ℂ) ^ p.val.1 *
        ∑ i : Choice p.val.2, (hookSign p.val.2 i : ℂ) *
          (planModule ℂ (size_axis μ) p i).character g).sum := by
  rw [character_spechtModuleℂ_intCast, specht_expansion, expansion_induced ℂ (size_axis μ)]

end HookLean.Young
