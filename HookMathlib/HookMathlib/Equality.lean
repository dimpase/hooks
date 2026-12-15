import HookMathlib.DoubleGrow
import HookMathlib.DoubleLoss
import HookMathlib.ExtremalWitness

/-!
# Equality in the quartic bound and the first deficit

In the maximum problem, normalize the second argument by conjugation
when the leg is longer than the arm. The distinction between shorter
length zero and positive shorter length is essential.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Extremal

variable {n a b : ℕ} {μ ν : n.Partition}

theorem quartic_necessity (ha : a < n) (hp : 0 < a) (hμ : rank μ ≤ 2)
    (he : kronecker μ μ (hookPartition n a ha) = Q a) : Separated 2 ((a+1)/2) μ := by
  let m := (a-1)/2
  have hcases : a = 2*m+1 ∨ a = 2*m+2 := by unfold m; omega
  rw [show (a+1)/2 = m+1 by omega]
  by_contra hs
  obtain ⟨N,hN,σ,hr,⟨p,heq,hlarge⟩,h⟩ := isolate_short_gap hμ ha hs
  have hlt := Loss.one_small_gap σ p hr heq hlarge hcases hN
  exact (h.trans_lt hlt).ne he

theorem quartic_iff (ha : a < n) (hμ : rank μ ≤ 2) (hν : rank ν ≤ 2) :
    kronecker μ ν (hookPartition n a ha) = Q a ↔
    μ = ν ∧ (a = 0 ∨ Separated 2 ((a+1)/2) μ) := by
  constructor
  · intro he
    obtain rfl := (quartic_bound ha hμ hν).2 he
    exact ⟨rfl, or_iff_not_imp_left.mpr fun h => quartic_necessity ha (by omega) hμ he⟩
  · rintro ⟨rfl,rfl|hs⟩
    · rw [kronecker_hook_zero, ite_eq_left rfl]
      rfl
    · exact separated_quartic ha hs

/-- **Theorem 1.4**, characterization of every pair, in row notation. -/
theorem quartic_equality (ha : a < n) (hμ : rank μ ≤ 2) (hν : rank ν ≤ 2) :
    kronecker μ ν (hookPartition n a ha) = Q (shorter n a) ↔
    μ = signPartner ν a ∧ (shorter n a = 0 ∨
      ∃ A B C D, B ≤ A ∧ 2 ≤ B ∧ (ofPartition μ).rowLens = double A B C D ∧
        ∀ x ∈ gaps A B C D, (shorter n a+1)/2 ≤ x) := by
  rw [hook_shorter, quartic_iff (shorter_lt ha) hμ (by rwa [rank_signPartner]),
    separated_iff_double]

/-- **Theorem 1.4**, including the endpoint and the exact size threshold. -/
theorem quartic_maximum (ha : a < n) :
    hookMax 2 n a ha ≤ Q (shorter n a) ∧
    (hookMax 2 n a ha = Q (shorter n a) ↔
      shorter n a = 0 ∨ 6*((shorter n a+1)/2)+4 ≤ n) := by
  refine ⟨hookMax_quartic ha, ?_, ?_⟩
  · intro he
    rw [hookMax_shorter 2 ha] at he
    obtain ⟨μ,ν,hμ,hν,h⟩ := hookMax_attained (by decide : 0 < 2) (shorter_lt ha)
    have hs := ((quartic_iff _ hμ hν).mp (h.symm.trans he)).2
    exact hs.imp_right size_of_separated
  · rintro (hz|hs)
    · apply le_antisymm (hookMax_quartic ha)
      rw [hz]
      exact hookMax_pos (by decide) ha
    · exact hookMax_quartic_of_size ha hs

/-- **Proposition 1.6**. The deficit is exactly 6m+3 for all m ≥ 0. -/
theorem first_beyond (m : ℕ) :
    kronecker (fourEqual m) (fourEqual m) (hookPartition (6*m+4) (2*m+1) (by omega)) =
      Q (2*m+1) - (6*m+3) :=
  (Nat.eq_sub_of_add_eq (Loss.first_beyond _ (rank_fourEqual m) (fourEqual_gap m) (by omega)))

theorem example_64 :
    kronecker (fourEqual 10) (fourEqual 10) (hookPartition 64 20 (by decide)) = 29131 ∧
    kronecker (fourEqual 10) (fourEqual 10) (hookPartition 64 21 (by decide)) = 35210 ∧
    hookPair (fourEqual 10) (fourEqual 10) 20 = 52958 ∧
    hookPair (fourEqual 10) (fourEqual 10) 21 = 64341 := by
  have h₁ : kronecker (fourEqual 10) (fourEqual 10) (hookPartition 64 19 (by decide)) = Q 19 :=
    fourEqual_quartic (by decide)
  have h₂ : kronecker (fourEqual 10) (fourEqual 10) (hookPartition 64 20 (by decide)) = 29131 :=
    fourEqual_quartic (by decide)
  have h₃ : kronecker (fourEqual 10) (fourEqual 10) (hookPartition 64 21 (by decide)) = 35210 :=
    first_beyond 10
  refine ⟨h₂,h₃,?_,?_⟩
  · rw [show 20 = 19+1 by rfl, hookPair_succ]
    simp only [hookValue, show 19+1 = 20 by rfl, show 20 < 6*10+4 by decide,
      show 19 < 6*10+4 by decide, ↓reduceDIte, h₁, h₂]
    decide
  · rw [show 21 = 20+1 by rfl, hookPair_succ]
    simp only [hookValue, show 20+1 = 21 by rfl, show 20 < 6*10+4 by decide,
      show 21 < 6*10+4 by decide, ↓reduceDIte, h₂, h₃]
    decide

end HookLean.Young
