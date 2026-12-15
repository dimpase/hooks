import HookMathlib.RankSupport
import HookMathlib.Kronecker
import HookMathlib.MatrixCharacter
import HookMathlib.Orbit

/-!
# Rank of a constituent

A pair of fixed colorings refines to a signed coloring by intersection
cells. For `d` and `e` pairs of blocks on the two axes, exactly `2de`
cells carry each sign. Pieri confines their product to the corresponding
hook, yielding Corollary 5.1 for the Specht multiplicity.
-/

noncomputable section
namespace HookLean.Young

open Equiv TauCeti YoungDiagram
variable {n d e : ℕ}

/-- A signed Young character is orthogonal to Specht characters outside
the hook given by its numbers of trivial and sign blocks. -/
theorem young_specht_zero {I : Type} [Fintype I] [DecidableEq I] (s : I → Bool)
    (r : I → ℕ) (hr : ∑ i, r i = n) (ν : n.Partition)
    (hν : (∑ i, if s i then 1 else 0) <
      (ofPartition ν).rowLen (∑ i, if s i then 0 else 1)) :
    ∑ g, youngChar s r g * spechtChar ν g = 0 := by
  have h := strip_product_vanishes s r ν hν
  rw [← ch_young s r hr, ch_apply, DirectSum.of_eq_same,
    stableSchurBasis_repr_stableFrobeniusCharacteristic,
    ClassFunction.characterPairing_symm, ClassFunction.characterPairing_apply] at h
  have hn : (Nat.card (Perm (Fin n)) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he := (mul_eq_zero.mp h).resolve_left (inv_ne_zero hn)
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_sum, Int.cast_zero]
  simpa only [youngClass_apply, ClassFunction.ofCharacter_apply, FDRep.character_ρ,
    character_spechtModuleℂ_intCast, spechtChar_inv, Int.cast_mul] using he

/-- A single unmarked block contributes the constant character. -/
private theorem one_block (g : Perm (Fin n)) :
    youngChar (fun _ : Unit => false) (fun _ => n) g = 1 := by
  let f : Coloring n (fun _ : Unit => n) :=
    ⟨fun _ => (), fun i => by cases i; simp [Fiber]⟩
  rw [youngChar, Finset.sum_eq_single_of_mem f (Finset.mem_univ _)]
  · have h : ∀ x, f.val (g x) = f.val x := fun _ => rfl
    rw [weight, dite_eq_left h]
    simp
  · intro y _ hy
    exact (hy (Subtype.ext (funext fun _ => Subsingleton.elim _ _))).elim

private abbrev CellIndex (d e : ℕ) := Fin (2*d) × Fin (2*e) × Unit

private def cellSign (p : CellIndex d e) : Bool :=
  jointSign Hooks.mark Hooks.mark (fun _ => false) p

private theorem sign_counts (d e : ℕ) :
    (∑ p : CellIndex d e, if cellSign p then 1 else 0) = 2*d*e ∧
    (∑ p : CellIndex d e, if cellSign p then 0 else 1) = 2*d*e := by
  let t := (interleave d).prodCongr ((interleave e).prodCongr (Equiv.refl Unit))
  rw [← Equiv.sum_comp t, ← Equiv.sum_comp t (fun p => if cellSign p then 0 else 1)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_unique, t, cellSign, jointSign,
    Paired.marked, Equiv.prodCongr_apply]
  simp [interleave_mark]
  ring

/-- Group a pair by intersection sizes, using a single unmarked layer
in the common refinement. -/
private theorem pair_zero (r : Fin (2*d) → ℕ) (v : Fin (2*e) → ℕ) (ν : n.Partition)
    (hν : 2*d*e < rank ν) :
    (∑ g, youngChar Hooks.mark r g * youngChar Hooks.mark v g * spechtChar ν g) = 0 := by
  classical
  have hr : 2*d*e < (ofPartition ν).rowLen (2*d*e) :=
    mem_iff_lt_rowLen.mp (((ofPartition ν).mk_mem_iff_lt_durfeeSize _).mpr hν)
  have h (g : Perm (Fin n)) := youngChar_refine Hooks.mark Hooks.mark (fun _ : Unit => false)
    r v (fun _ => n) g
  simp only [one_block, mul_one] at h
  simp_rw [h, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  have ht : ∑ p, (x.val p).val = n := by
    have h₁ := x.property.2.2 ()
    simpa only [Fintype.sum_prod_type, Fintype.sum_unique] using h₁
  apply young_specht_zero (@cellSign d e) _ ht ν
  rw [(sign_counts d e).1, (sign_counts d e).2]
  exact hr

/-- **Corollary 5.1.** For two partitions of Durfee ranks `d,e`, every
constituent of their tensor product has Durfee rank at most `2de`. -/
theorem rank_bound (μ ν ξ : n.Partition) (h : 0 < kronecker μ ν ξ) :
    rank ξ ≤ 2 * rank μ * rank ν := by
  by_contra! hξ
  have hz : (∑ g, spechtChar μ g * spechtChar ν g * spechtChar ξ g) = 0 := by
    simp_rw [specht_eq_matrix μ, specht_eq_matrix ν, Hooks.expandedChar,
      Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun Q _ => ?_
    let r := Hooks.margin (coordinates μ) P
    let v := Hooks.margin (coordinates ν) Q
    calc
      _ = Hooks.sign (coordinates μ) P * Hooks.sign (coordinates ν) Q *
          ∑ g, youngChar Hooks.mark r g * youngChar Hooks.mark v g * spechtChar ξ g := by
        rw [Finset.mul_sum]
        dsimp only [r, v]
        exact Finset.sum_congr rfl fun _ _ => by ac_rfl
      _ = 0 := by rw [pair_zero r v ξ hξ, mul_zero]
  rw [specht_product_sum] at hz
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr n.factorial_ne_zero)
    (Nat.cast_ne_zero.mpr h.ne')) hz

/-- A violated rank inequality on any axis certifies a zero coefficient. -/
theorem zero_of_rank (μ ν ξ : n.Partition)
    (h : 2 * rank μ * rank ν < rank ξ ∨ 2 * rank ν * rank ξ < rank μ ∨
      2 * rank ξ * rank μ < rank ν) : kronecker μ ν ξ = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro h₁
  have h₂ : 0 < kronecker ν ξ μ := by rwa [← kronecker_rotate μ]
  have h₃ : 0 < kronecker ξ μ ν := by rwa [← kronecker_rotate ν]
  rcases h with h | h | h
  · exact h.not_ge (rank_bound _ _ _ h₁)
  · exact h.not_ge (rank_bound _ _ _ h₂)
  · exact h.not_ge (rank_bound _ _ _ h₃)

/-- For two double hooks the third axis needs at most sixteen blocks. -/
theorem double_hook_blocks (μ ν ξ : n.Partition) (hμ : rank μ = 2) (hν : rank ν = 2)
    (h : 0 < kronecker μ ν ξ) : 2 * rank ξ ≤ 16 := by
  have hr := rank_bound μ ν ξ h
  rw [hμ, hν] at hr
  omega

end HookLean.Young
