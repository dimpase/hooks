import HookMathlib.RestrictionBlocks
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

/-!
# Dimensions, hook products, and the ratio bound

Evaluate the restriction formula at the identity, with all multiplicities
nonnegative. Each summand gives a bound by the full dimension.
-/

noncomputable section
namespace HookLean.Appendix
open TauCeti YoungDiagram Young Module Equiv ClassFunction

variable {n v w : ℕ}

/-- Dimension of the rational Specht module. -/
def degree (ρ : Nat.Partition n) : ℕ := finrank ℚ (spechtModule (R := ℚ) ρ)

theorem degree_complex (ρ : Nat.Partition n) :
    finrank ℂ (spechtModuleℂ ρ) = degree ρ := finrank_spechtModuleℂ ρ

theorem degree_pos (ρ : Nat.Partition n) : 0 < degree ρ := finrank_spechtModule_pos ρ

def hooks (D : YoungDiagram) : ℕ := ∏ c ∈ D.cells, D.hookLength c

theorem degree_mul_hooks (ρ : Nat.Partition n) :
    degree ρ * hooks (ofPartition ρ) = n.factorial :=
  finrank_spechtModule_mul_prod_hookLength ρ

theorem degree_le (ρ : Nat.Partition n) : degree ρ ≤ n.factorial := by
  rw [← degree_mul_hooks ρ]
  have hp : 0 < degree ρ * hooks (ofPartition ρ) := by
    rw [degree_mul_hooks]
    exact Nat.factorial_pos _
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hp)

/-- The dimension ratio of the appendix, over the reals. -/
def ratio (ρ : Nat.Partition n) (μ : Nat.Partition v) (ν : Nat.Partition w) : ℝ :=
  (degree ρ : ℝ) / ((degree μ : ℝ) * (degree ν : ℝ))

theorem ratio_pos (ρ : Nat.Partition n) (μ : Nat.Partition v) (ν : Nat.Partition w) :
    0 < ratio ρ μ ν :=
  div_pos (Nat.cast_pos.mpr (degree_pos ρ))
    (mul_pos (Nat.cast_pos.mpr (degree_pos μ)) (Nat.cast_pos.mpr (degree_pos ν)))

theorem degree_restriction (ρ : Nat.Partition (v+w)) :
    degree ρ = ∑ μ : Nat.Partition v, ∑ ν : Nat.Partition w, lr ρ μ ν * (degree μ * degree ν) := by
  have h := congrArg (fun f : ClassFunction ℂ (Perm (Fin v) × Perm (Fin w)) => f.val 1)
    (specht_restriction ρ)
  apply Nat.cast_injective (R := ℂ)
  simpa only [comap_apply, map_one, spechtClass_apply, Submodule.coe_sum, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, externalProduct_apply,
    Prod.fst_one, Prod.snd_one, spechtChar_one, Int.cast_natCast, Nat.cast_sum,
    Nat.cast_mul, degree] using h

theorem lr_mul_degree_le (ρ : Nat.Partition (v+w)) (μ : Nat.Partition v)
    (ν : Nat.Partition w) : lr ρ μ ν * (degree μ * degree ν) ≤ degree ρ := by
  rw [degree_restriction ρ]
  exact le_trans (Finset.single_le_sum
    (f := fun β => lr ρ μ β * (degree μ * degree β)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ ν)) (Finset.single_le_sum
      (f := fun α => ∑ β : Nat.Partition w, lr ρ α β * (degree α * degree β))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ μ))

theorem lr_le_ratio (ρ : Nat.Partition n) (μ : Nat.Partition v)
    (ν : Nat.Partition w) (h : n = v+w) : (lr ρ μ ν : ℝ) ≤ ratio ρ μ ν := by
  subst n
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr (degree_pos μ))
    (Nat.cast_pos.mpr (degree_pos ν)))).mpr
  exact_mod_cast lr_mul_degree_le ρ μ ν

end HookLean.Appendix
