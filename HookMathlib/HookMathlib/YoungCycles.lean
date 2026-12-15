import HookMathlib.OrbitEquiv
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Cycle partitions on a disjoint union of blocks

For a coloring fixed by a permutation, its full list of cycle lengths,
including fixed points, is the sum of the lists for the restrictions.
This is the factorization needed in the Frobenius characteristic.
-/

noncomputable section
namespace HookLean.Young
open Equiv

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  (f : Fin n → I) (g : Perm (Fin n)) (h : ∀ x, f (g x) = f x)

private def onBlocks (s : Finset I) : Perm (Fin n) :=
  Perm.ofSubtype (g.subtypePerm (p := fun x => f x ∈ s) (fun x => by rw [h x]))

omit [Fintype I] in
private theorem onBlocks_apply (s : Finset I) (x : Fin n) :
    onBlocks f g h s x = if f x ∈ s then g x else x := by
  unfold onBlocks
  split
  · exact Perm.ofSubtype_subtypePerm_of_mem _ (by assumption)
  · exact Perm.ofSubtype_subtypePerm_of_not_mem _ (by assumption)

omit [Fintype I] in
private theorem onBlocks_cycleType (s : Finset I) :
    (onBlocks f g h s).cycleType = ∑ i ∈ s, (fiberPerm f g h i).cycleType := by
  induction s using Finset.induction_on with
  | empty =>
    have : onBlocks f g h ∅ = 1 := by ext x; simp [onBlocks_apply]
    simp [this]
  | @insert i s hi ih =>
    have hi' : onBlocks f g h {i} = Perm.ofSubtype (fiberPerm f g h i) := by
      apply Equiv.ext; intro x
      simp only [onBlocks_apply, Finset.mem_singleton]
      unfold fiberPerm
      split
      · exact (Perm.ofSubtype_subtypePerm_of_mem _ (by assumption)).symm
      · exact (Perm.ofSubtype_subtypePerm_of_not_mem _ (by assumption)).symm
    have he : onBlocks f g h (insert i s) = onBlocks f g h {i} * onBlocks f g h s := by
      apply Equiv.ext; intro x
      simp only [Perm.mul_apply, onBlocks_apply, Finset.mem_singleton, Finset.mem_insert]
      by_cases hx : f x ∈ s
      · have hne : f x ≠ i := fun e => hi (e ▸ hx)
        simp [hx, h x, hne]
      · simp [hx]
    have hd : Perm.Disjoint (onBlocks f g h {i}) (onBlocks f g h s) := by
      intro x
      by_cases hx : f x = i
      · right; simp [onBlocks_apply, hx, hi]
      · left; simp [onBlocks_apply, hx]
    rw [he, hd.cycleType_mul, ih, hi', Perm.cycleType_ofSubtype, Finset.sum_insert hi]

theorem cycleType_fibers :
    g.cycleType = ∑ i, (fiberPerm f g h i).cycleType := by
  have : onBlocks f g h Finset.univ = g := by ext; simp [onBlocks_apply]
  exact (congrArg Perm.cycleType this.symm).trans (onBlocks_cycleType f g h Finset.univ)

private theorem replicate_sum_one (a : I → ℕ) :
    Multiset.replicate (∑ i, a i) 1 = ∑ i, Multiset.replicate (a i) (1 : ℕ) := by
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.replicate_add, ih]

theorem partition_fibers :
    g.partition.parts = ∑ i, (fiberPerm f g h i).partition.parts := by
  have hcard := Fintype.card_congr (sigmaFiberEquiv f)
  rw [Fintype.card_sigma] at hcard
  simp only [Perm.parts_partition, ← Perm.sum_cycleType, Finset.sum_add_distrib]
  rw [cycleType_fibers f g h, Multiset.sum_sum, ← replicate_sum_one,
    Finset.sum_tsub_distrib _ (fun i _ => Perm.sum_cycleType_le _), hcard]

/-- Transport between an arbitrary finite set and a numbered block preserves
all cycle lengths, including parts of size one. -/
theorem partition_transport {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (e : A ≃ B) (p : Perm A) :
    (e.permCongr p).partition.parts = p.partition.parts := by
  let e' : A ≃ {_b : B // True} := e.trans (subtypeUnivEquiv fun _ => trivial).symm
  have he : e.permCongr p = p.extendDomain e' := by
    ext b
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [permCongr_apply, symm_apply_apply]
    exact (Perm.extendDomain_apply_image p e' a).symm
  simp only [Perm.parts_partition, ← Perm.sum_cycleType, he,
    Perm.cycleType_extendDomain, Fintype.card_congr e]

end HookLean.Young
