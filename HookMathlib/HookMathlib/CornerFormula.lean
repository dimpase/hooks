import HookMathlib.CornerLR
import HookMathlib.Restriction
import HookMathlib.Transpose
import TauCeti.Combinatorics.Enumerative.Partition.Small

/-!
# The corner formula in Section 1.3

If c is the number of removable corners then the coefficients for leg
lengths one and two in the tensor square are c-1 and (c-1)².
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset TauCeti

variable {n : ℕ} (μ : Nat.Partition n)

theorem hookPair_one (hn : 1 < n) :
    hookPair μ μ 1 = (ofPartition μ).corners.card := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn.le
  rw [hookPair_lr_add μ μ hn, ← Nat.choose_one_right (ofPartition μ).corners.card,
    ← lr_row_column (m := m) μ]
  refine sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_unique, Subsingleton.elim (default : Nat.Partition 1) (Nat.Partition.indiscrete 1),
    Subsingleton.elim (Nat.Partition.indiscrete 1).conjugate (Nat.Partition.ones 1)]

private theorem partitions_two (β : Nat.Partition 2) :
    β = Nat.Partition.indiscrete 2 ∨ β = Nat.Partition.ones 2 := by
  rcases β.sort_parts_two with h | h
  · left
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq β.parts (· ≥ ·), h, Nat.Partition.indiscrete_parts (by decide)]
    rfl
  · right
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq β.parts (· ≥ ·), h, Nat.Partition.ones_parts]
    rfl

private theorem sum_two (f : Nat.Partition 2 → ℤ) :
    ∑ β, f β * f β.conjugate =
      2 * (f (Nat.Partition.indiscrete 2) * f (Nat.Partition.ones 2)) := by
  have hc : (Nat.Partition.indiscrete 2).conjugate = Nat.Partition.ones 2 := by
    rw [← hookPartition_zero 1, conjugate_hook]
    exact hookPartition_last 1
  have hd : (Nat.Partition.ones 2).conjugate = Nat.Partition.indiscrete 2 := by
    rw [← hc, Nat.Partition.conjugate_conjugate]
  have hne : Nat.Partition.indiscrete 2 ≠ Nat.Partition.ones 2 := by
    intro h
    have he := congrArg (fun x => x.parts.card) h
    rw [Nat.Partition.indiscrete_parts (by decide), Nat.Partition.ones_parts,
      Multiset.card_singleton, Multiset.card_replicate] at he
    contradiction
  rw [Fintype.sum_eq_add _ _ hne (fun x hx => ((partitions_two x).elim hx.1 hx.2).elim), hc, hd]
  ring

theorem hookPair_two (hn : 2 < n) :
    hookPair μ μ 2 = 2 * ((ofPartition μ).corners.card.choose 2 : ℤ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn.le
  rw [hookPair_lr_add μ μ hn, ← lr_row_column (m := m) μ, Finset.mul_sum]
  exact sum_congr rfl (fun α _ => sum_two (fun β => lr μ α β))

theorem corner_one (hn : 1 < n) :
    kronecker μ μ (hookPartition n 1 hn) = (ofPartition μ).corners.card - 1 := by
  have h := hookPair_one μ hn
  simp only [hookPair_succ, hookValue, hn, show 0 < n by omega, ↓reduceDIte,
    kronecker_hook_zero, ↓reduceIte] at h
  have he : kronecker μ μ (hookPartition n 1 hn) + 1 = (ofPartition μ).corners.card := by
    exact_mod_cast h
  rw [← he, Nat.add_sub_cancel]

theorem corner_two (hn : 2 < n) :
    kronecker μ μ (hookPartition n 2 hn) = ((ofPartition μ).corners.card - 1)^2 := by
  have hc := Finset.card_pos.mpr (corners_nonempty (μ := ofPartition μ) (by
    rw [card_ofPartition]; omega))
  obtain ⟨c,hc⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have h := hookPair_two μ hn
  simp only [hookPair_succ, hookValue, hn, show 1 < n by omega, ↓reduceDIte,
    corner_one, hc, Nat.succ_sub_one] at h
  have hmul : 2 * (c+1).choose 2 = c^2 + c := by
    rw [Nat.mul_comm, ← Nat.add_one_mul_choose_eq c 1, Nat.choose_one_right]
    ring
  have he : kronecker μ μ (hookPartition n 2 hn) + c = 2 * (c+1).choose 2 := by
    exact_mod_cast h
  rw [hc, Nat.succ_sub_one]
  exact Nat.add_right_cancel (he.trans hmul)

end HookLean.Young
