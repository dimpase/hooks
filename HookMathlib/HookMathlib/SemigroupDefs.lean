import HookMathlib.GrowthPartition

/-!
# Componentwise addition of partitions

The predicate form accommodates a target partition chosen independently,
for example a hook whose first row is extended. Adding a fixed partition
is injective since all row lengths are recoverable.
-/

namespace HookLean.Semigroup
open YoungDiagram

variable {n m : ℕ}

/-- The rows of the third partition are the sums of the corresponding
rows of the first two, extended by zeros. -/
def Adds (μ : Nat.Partition n) (α : Nat.Partition m) (ρ : Nat.Partition (n+m)) : Prop :=
  ∀ i, (ofPartition ρ).rowLen i = (ofPartition μ).rowLen i + (ofPartition α).rowLen i

def plus (μ : Nat.Partition n) (α : Nat.Partition m) : Nat.Partition (n+m) :=
  (ofPartition (Growth.addScaled μ α 1)).toPartition (by rw [card_ofPartition, one_mul])

theorem adds_plus (μ : Nat.Partition n) (α : Nat.Partition m) : Adds μ α (plus μ α) := by
  intro i
  rw [plus, ofPartition_toPartition, Growth.rowLen_addScaled, one_mul]

theorem plus_injective (α : Nat.Partition m) :
    Function.Injective (fun μ : Nat.Partition n => plus μ α) := by
  intro μ ν h
  change plus μ α = plus ν α at h
  apply ofPartition_injective
  apply rowLen_injective
  funext i
  apply Nat.add_right_cancel (m := (ofPartition α).rowLen i)
  rw [← adds_plus μ α i, ← adds_plus ν α i, h]

theorem Adds.eq_plus {μ : Nat.Partition n} {α : Nat.Partition m} {ρ : Nat.Partition (n+m)}
    (h : Adds μ α ρ) : ρ = plus μ α := by
  apply ofPartition_injective
  apply rowLen_injective
  exact funext fun i => (h i).trans (adds_plus μ α i).symm

end HookLean.Semigroup
