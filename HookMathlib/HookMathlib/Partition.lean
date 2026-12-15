import HookMathlib.Index

/-!
# Partition numbers in the interpolation grid

A point on the top layer of the grid is a partition in multiplicity
coordinates. The equivalence below identifies it with the Mathlib type
of multisets of positive parts having the prescribed sum.
-/

namespace HookLean.Symmetric

/-- Compress a partition to its multiplicities, or expand the multiplicities
into its multiset of parts. -/
def partitionEquiv (n : Nat) : ↥(Grid.layer n n).toFinset ≃ Nat.Partition n where
  toFun a :=
    { parts := partsOf (weights n) a.val
      parts_pos := fun hi => (mem_weights.mp (mem_of_mem_partsOf hi)).1
      parts_sum := (sum_partsOf _ _).trans
        (Grid.mem_layer.mp (List.mem_toFinset.mp a.property)).2.1 }
  invFun p := ⟨(weights n).map (fun i => p.parts.count i), by
    obtain ⟨g,hg⟩ := exists_with_parts p.parts (fun _ h => p.parts_pos h) p.parts_sum
    rw [List.mem_toFinset, ← hg]
    exact idx_mem g⟩
  left_inv a := by
    apply Subtype.ext
    exact counts_partsOf (weights_nodup n)
      (by simpa using (Grid.mem_layer.mp (List.mem_toFinset.mp a.property)).1)
  right_inv p := by
    apply Nat.Partition.ext
    change partsOf (weights n) ((weights n).map (fun i => p.parts.count i)) = p.parts
    obtain ⟨g,hg⟩ := exists_with_parts p.parts (fun _ h => p.parts_pos h) p.parts_sum
    rw [← hg]
    exact partsOf_idx g

theorem p_eq_card (n : Nat) : Grid.p n = Fintype.card (Nat.Partition n) := by
  rw [← Fintype.card_congr (partitionEquiv n), Fintype.card_coe,
    List.toFinset_card_of_nodup (Grid.nodup_layer n n)]
  rfl

/-- Exact cardinality of the grid in terms of the usual partition numbers. -/
theorem points_card (n : Nat) :
    (Grid.points n).length =
      ((List.range (n+1)).map fun i => Fintype.card (Nat.Partition i)).sum := by
  rw [Grid.length_points, show Grid.p = fun i => Fintype.card (Nat.Partition i)
      from funext p_eq_card]

theorem points_card_le (n : Nat) :
    (Grid.points n).length ≤ (n+1) * Fintype.card (Nat.Partition n) := by
  rw [← p_eq_card]
  exact Grid.length_points_le n

end HookLean.Symmetric

