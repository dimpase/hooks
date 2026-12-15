import HookMathlib.HookNeighbours
import HookMathlib.HookMax

/-!
# The exact rank-one case of the hook maximum

The triangle inequalities govern the three legs up to perimeter
2(n-1). Above it, transpose the first two hooks and the remaining
triangle inequality fails. Thus three hooks have multiplicity at most
one, with the exact criterion for equality.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {n a b c : ℕ}

private theorem threeHooks_short (ha : a < n) (hb : b < n) (hc : c < n)
    (hs : a+b+c+2 ≤ 2*n) :
    kronecker (hookPartition n a ha) (hookPartition n b hb) (hookPartition n c hc) =
      if Triangle a b c then 1 else 0 := by
  have he := TripleHook.inner_eq ha hb hc hs
  simp only [TripleHook.inner, hookTrace, ha, hb, hc, ↓reduceDIte, specht_product_sum,
    TripleHook.candidate] at he
  apply Nat.cast_injective (R := ℤ)
  apply mul_left_cancel₀ (show (n.factorial : ℤ) ≠ 0 from Nat.cast_ne_zero.mpr n.factorial_ne_zero)
  rw [he]
  split <;> simp

/-- The Kronecker coefficients when all three arguments are hooks. -/
theorem three_hooks (ha : a < n) (hb : b < n) (hc : c < n) :
    kronecker (hookPartition n a ha) (hookPartition n b hb) (hookPartition n c hc) =
      if Triangle a b c ∧ a+b+c ≤ 2*(n-1) then 1 else 0 := by
  by_cases hs : a+b+c ≤ 2*(n-1)
  · simp only [threeHooks_short ha hb hc (by omega), and_iff_left hs]
  · have ht : ¬Triangle (n-1-a) (n-1-b) c := by unfold Triangle; omega
    rw [← conjugate_both, conjugate_hook, conjugate_hook, threeHooks_short _ _ hc (by omega),
      ite_eq_right ht, ite_eq_right (fun h => hs h.2)]

theorem hook_of_rank_le_one (μ : n.Partition) (hn : 0 < n) (h : rank μ ≤ 1) :
    ∃ a, ∃ ha : a < n, μ = hookPartition n a ha := by
  have hr : (axis μ).length = 1 := (length_axis μ).trans (le_antisymm h (rank_pos μ hn))
  obtain ⟨⟨p,q⟩,he⟩ := List.length_eq_one_iff.mp hr
  have hs := size_axis μ
  rw [he] at hs
  simp only [Paired.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
  refine ⟨q,by omega,ofPartition_injective (frobeniusCoordinates_injective ?_)⟩
  change axis μ = axis (hookPartition n q _)
  rw [he, axis_hook]
  simp [Paired.hook, show n-1-q = p by omega]

/-- The constants in Theorem 1.3 can both be taken equal to one in rank one. -/
theorem maximum_one (ha : a < n) : hookMax 1 n a ha = 1 := by
  refine le_antisymm (hookMax_le ha ?_) (hookMax_pos (by decide) ha)
  intro μ ν hμ hν
  obtain ⟨b,hb,rfl⟩ := hook_of_rank_le_one μ (by omega) hμ
  obtain ⟨c,hc,rfl⟩ := hook_of_rank_le_one ν (by omega) hν
  rw [three_hooks]
  split <;> omega

end HookLean.Young
