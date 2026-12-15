import HookLean.Grid
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes

/-!
# Conjugacy classes and the top layer of the interpolation grid

The Mathlib cycle type omits fixed points. The partition of a permutation
adds them as parts of size one. Its vector of multiplicities is the index
used by the forward-difference calculation.
-/

namespace HookLean.Symmetric

open Equiv

def idx {n : Nat} (g : Perm (Fin n)) : List Nat :=
  (weights n).map (fun i => g.partition.parts.count i)

theorem weights_nodup (n : Nat) : (weights n).Nodup :=
  List.Nodup.map (fun _ _ h => Nat.succ.inj h) List.nodup_range

theorem mem_weights {n i : Nat} : i ∈ weights n ↔ 0 < i ∧ i ≤ n := by
  simp only [weights, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · intro hi
    exact ⟨i-1, by omega, by omega⟩

theorem mem_weights_of_mem_parts {n i : Nat} {g : Perm (Fin n)}
    (hi : i ∈ g.partition.parts) : i ∈ weights n :=
  mem_weights.mpr ⟨g.partition.parts_pos hi, by simpa using Nat.Partition.le_of_mem_parts hi⟩

/-- Expand multiplicities back to a multiset of part sizes. -/
def partsOf : List Nat → List Nat → Multiset Nat
  | w :: ws, a :: as => Multiset.replicate a w + partsOf ws as
  | _, _ => 0

theorem sum_partsOf (ws a : List Nat) : (partsOf ws a).sum = wt ws a := by
  induction ws generalizing a with
  | nil => simp [partsOf, wt]
  | cons w ws ih =>
    cases a with
    | nil => simp [partsOf, wt]
    | cons x xs =>
      simp [partsOf, Multiset.sum_add, Multiset.sum_replicate, ih, wt, mul_comm]

theorem mem_of_mem_partsOf {i : Nat} {ws a : List Nat} (hi : i ∈ partsOf ws a) :
    i ∈ ws := by
  induction ws generalizing a with
  | nil => simp [partsOf] at hi
  | cons w ws ih =>
    cases a with
    | nil => simp [partsOf] at hi
    | cons x xs =>
      rw [partsOf, Multiset.mem_add] at hi
      exact List.mem_cons.mpr (hi.imp Multiset.eq_of_mem_replicate ih)

theorem counts_partsOf {ws a : List Nat} (hn : ws.Nodup) (hl : a.length = ws.length) :
    ws.map (fun i => (partsOf ws a).count i) = a := by
  induction ws generalizing a with
  | nil => simp_all
  | cons w ws ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    cases a with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [partsOf, List.map_cons, Multiset.count_add, Multiset.count_replicate_self,
        Multiset.count_eq_zero_of_notMem (fun hi => hnot (mem_of_mem_partsOf hi)), add_zero]
      congr 1
      refine Eq.trans ?_ (ih hnd hl)
      apply List.map_congr_left
      intro i hi
      have hne : w ≠ i := fun e => hnot (e.symm ▸ hi)
      rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right hne, zero_add]

private theorem count_in_partsOf_counts {ws : List Nat} (hn : ws.Nodup)
    (s : Multiset Nat) {i : Nat} (hi : i ∈ ws) :
    (partsOf ws (ws.map (fun j => s.count j))).count i = s.count i := by
  induction ws with
  | nil => simp at hi
  | cons w ws ih =>
    obtain ⟨hnot, hnd⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, partsOf, Multiset.count_add, Multiset.count_replicate]
    rcases List.mem_cons.mp hi with rfl | h
    · rw [ite_eq_left rfl, Multiset.count_eq_zero_of_notMem
        (fun hx => hnot (mem_of_mem_partsOf hx)), add_zero]
    · have hne : w ≠ i := fun e => hnot (e.symm ▸ h)
      rw [ite_eq_right hne, zero_add, ih hnd h]

theorem partsOf_idx {n : Nat} (g : Perm (Fin n)) :
    partsOf (weights n) (idx g) = g.partition.parts := by
  apply Multiset.ext.mpr
  intro i
  by_cases hi : i ∈ weights n
  · exact count_in_partsOf_counts (weights_nodup n) g.partition.parts hi
  · rw [Multiset.count_eq_zero_of_notMem (fun h => hi (mem_of_mem_partsOf h)),
        Multiset.count_eq_zero_of_notMem (fun h => hi (mem_weights_of_mem_parts h))]

theorem idx_mem {n : Nat} (g : Perm (Fin n)) : idx g ∈ Grid.layer n n := by
  apply Grid.mem_layer.mpr
  refine ⟨by simp [idx], ?_, le_rfl⟩
  rw [← sum_partsOf, partsOf_idx, g.partition.parts_sum, Fintype.card_fin]

theorem idx_eq_iff {n : Nat} (g h : Perm (Fin n)) : idx g = idx h ↔ g.cycleType = h.cycleType := by
  rw [← Perm.isConj_iff_cycleType_eq, Perm.partition_eq_of_isConj]
  constructor
  · intro e
    rw [Nat.Partition.ext_iff, ← partsOf_idx, ← partsOf_idx h, e]
  · intro e
    simp only [idx, e]

theorem idx_inv {n : Nat} (g : Perm (Fin n)) : idx g⁻¹ = idx g :=
  (idx_eq_iff _ _).mpr (Perm.cycleType_inv g)


/-- Realize every multiset of positive integers summing to n. Remove the
ones, realize all nontrivial cycles, then recover exactly the given number
of fixed points from the support size. -/
theorem exists_with_parts {n : Nat} (s : Multiset Nat)
    (hpos : ∀ i ∈ s, 0 < i) (hs : s.sum = n) :
    ∃ g : Perm (Fin n), g.partition.parts = s := by
  let t := s.filter (fun i => 2 ≤ i)
  let u := s.filter (fun i => ¬ 2 ≤ i)
  have hu : u = Multiset.replicate u.card 1 := by
    apply Multiset.eq_replicate_card.mpr
    intro i hi
    obtain ⟨hi', hi''⟩ := Multiset.mem_filter.mp hi
    have := hpos i hi'
    omega
  have split : t + Multiset.replicate u.card 1 = s := by
    rw [← hu]
    exact Multiset.filter_add_not (fun i => 2 ≤ i) s
  have hu' : t.sum + u.card = n := by
    rw [← split, Multiset.sum_add, Multiset.sum_replicate] at hs
    simpa using hs
  have ht : ∀ i ∈ t, 2 ≤ i := fun _ hi => (Multiset.mem_filter.mp hi).2
  obtain ⟨g, hg⟩ := (Perm.exists_with_cycleType_iff (Fin n) (m := t)).mpr
    ⟨by rw [Fintype.card_fin]; omega, ht⟩
  refine ⟨g, ?_⟩
  rw [Perm.parts_partition, ← Perm.sum_cycleType, hg, Fintype.card_fin,
      show n - t.sum = u.card by omega]
  exact split

theorem idx_surjective {n : Nat} {a : List Nat} (ha : a ∈ Grid.layer n n) :
    ∃ g : Perm (Fin n), idx g = a := by
  obtain ⟨hl, hw, _⟩ := Grid.mem_layer.mp ha
  obtain ⟨g, hg⟩ := exists_with_parts (n := n) (partsOf (weights n) a)
    (fun _ hi => (mem_weights.mp (mem_of_mem_partsOf hi)).1)
    (by rwa [sum_partsOf])
  refine ⟨g, ?_⟩
  simp only [idx, hg]
  exact counts_partsOf (weights_nodup n) (by simpa using hl)

end HookLean.Symmetric

