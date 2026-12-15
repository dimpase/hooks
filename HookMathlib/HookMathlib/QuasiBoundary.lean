import HookMathlib.QuasiDifference
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/-!
# Boundary slices of a finite counting problem

A slice fixes coordinates outside `s` at `b` and puts a lower bound `b`
on the remaining coordinates. Increasing any collection of lower bounds
removes a disjoint union of slices with fewer free coordinates. Their
signed counts can be added without inclusion-exclusion.
-/

noncomputable section
namespace HookLean.Growth
open scoped Classical

variable {I : Type}

theorem wcount_union {S T : Set (I → ℕ)} (hS : S.Finite) (hT : T.Finite)
    (hd : Disjoint S T) (w : (I → ℕ) → ℤ) :
    wcount (S ∪ T) w = wcount S w + wcount T w := by
  simp only [wcount, hS, hT, hS.union hT, ↓reduceDIte, Set.Finite.toFinset_union hS hT]
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hd (hS.mem_toFinset.mp hx) (hT.mem_toFinset.mp hy)

theorem wcount_empty (w : (I → ℕ) → ℤ) : wcount ∅ w = 0 := by simp [wcount]

namespace Slice

variable (F : ℕ → Set (I → ℕ)) (w : (I → ℕ) → ℤ)

/-- Only coordinates in `s` are free to increase. -/
def part (s : Finset I) (b : I → ℕ) (t : ℕ) : Set (I → ℕ) :=
  {x | x ∈ F t ∧ b ≤ x ∧ ∀ i ∉ s, x i = b i}

def count (s : Finset I) (b : I → ℕ) (t : ℕ) : ℤ := wcount (part F s b t) w

variable (hF : ∀ t, (F t).Finite)
include hF

theorem finite (s : Finset I) (b : I → ℕ) (t : ℕ) : (part F s b t).Finite :=
  (hF t).subset (fun _ hx => hx.1)

theorem split {s : Finset I} (b : I → ℕ) {i : I} (hi : i ∈ s) (t : ℕ) :
    count F w s b t =
      count F w (s.erase i) b t + count F w s (Function.update b i (b i + 1)) t := by
  let c := Function.update b i (b i + 1)
  have hc : c i = b i + 1 := Function.update_self ..
  have he (j : I) (hj : j ≠ i) : c j = b j := Function.update_of_ne hj ..
  have hle : b ≤ c := fun j => by
    by_cases hj : j = i
    · rw [hj, hc]; exact Nat.le_succ _
    · rw [he j hj]
  have heq : part F s b t = part F (s.erase i) b t ∪ part F s c t := by
    ext x
    constructor
    · rintro ⟨hx,hb,hfix⟩
      by_cases h : x i = b i
      · left
        refine ⟨hx,hb,fun j hj => ?_⟩
        by_cases hij : j = i
        · exact hij.symm ▸ h
        · exact hfix j fun hjs => hj (Finset.mem_erase.mpr ⟨hij,hjs⟩)
      · right
        refine ⟨hx,fun j => ?_,fun j hj => (hfix j hj).trans (he j (by rintro rfl; contradiction)).symm⟩
        by_cases hij : j = i
        · rw [hij,hc]
          exact Nat.lt_of_le_of_ne (hb i) (Ne.symm h)
        · rw [he j hij]; exact hb j
    · rintro (⟨hx,hb,hfix⟩ | ⟨hx,hb,hfix⟩)
      · exact ⟨hx,hb,fun j hj => hfix j fun h => hj (Finset.mem_of_mem_erase h)⟩
      · exact ⟨hx,hle.trans hb,fun j hj => (hfix j hj).trans (he j (by rintro rfl; contradiction))⟩
  have hd : Disjoint (part F (s.erase i) b t) (part F s c t) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h := hx.2.2 i (Finset.notMem_erase _ _)
    have h' := hy.2.1 i
    rw [hc, h] at h'
    exact Nat.not_succ_le_self _ h'
  unfold count
  rw [heq]
  exact wcount_union (finite F hF _ _ _) (finite F hF _ _ _) hd w

/-- Raising lower bounds costs only counts on proper faces. -/
theorem boundary [Fintype I] (s : Finset I)
    (ih : ∀ u ⊂ s, ∀ a, EventuallyQP (count F w u a))
    (b c : I → ℕ) (hle : b ≤ c) (hfix : ∀ i ∉ s, c i = b i) :
    EventuallyQP (fun t => count F w s b t - count F w s c t) := by
  by_cases he : b = c
  · subst c
    simpa only [sub_self] using (EventuallyQP.const 0)
  have hex : ∃ i, b i < c i := by
    by_contra! h
    exact he (le_antisymm hle h)
  obtain ⟨i,hi⟩ := hex
  have hi' : i ∈ s := by
    by_contra hx
    exact hi.ne (hfix i hx).symm
  let d := Function.update b i (b i+1)
  have hd : d i = b i+1 := Function.update_self ..
  have heq (j : I) (hj : j ≠ i) : d j = b j := Function.update_of_ne hj ..
  have hd₁ : b ≤ d := fun j => by
    by_cases h : j = i
    · rw [h, hd]; exact Nat.le_succ _
    · rw [heq j h]
  have hd₂ : d ≤ c := fun j => by
    by_cases h : j = i
    · rw [h, hd]; exact hi
    · rw [heq j h]; exact hle j
  have inner := boundary s ih d c hd₂ fun j hj =>
    (hfix j hj).trans (heq j (by rintro rfl; contradiction)).symm
  apply ((ih _ (Finset.erase_ssubset hi') b).add inner).congr
  intro t
  rw [split F w hF b hi' t]
  exact (add_sub_assoc _ _ _).symm
termination_by (∑ i, c i) - ∑ i, b i
decreasing_by
  have h₁ : ∑ j, b j < ∑ j, d j :=
    Finset.sum_lt_sum (fun j _ => hd₁ j) ⟨i,Finset.mem_univ _,by rw [hd]; exact Nat.lt_succ_self _⟩
  have h₂ : ∑ j, d j ≤ ∑ j, c j := Finset.sum_le_sum fun j _ => hd₂ j
  exact Nat.sub_lt_sub_left (lt_of_lt_of_le h₁ h₂) h₁

end Slice
end HookLean.Growth
