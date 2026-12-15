import HookLean.ClassBound
import HookMathlib.Index
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# Class sizes for multiplicity vectors

Mathlib's cycle type omits fixed points. The partition of a permutation
adds those back as parts of size 1. The factor at 1 in the centralizer
product is the factorial of the number of fixed points.
-/

namespace HookLean.Symmetric

open Equiv

/-- The recursive factorial in the integer implementation agrees with Mathlib. -/
theorem fact_eq (n : ℕ) : fact n = Nat.factorial n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fact, Nat.factorial_succ, ih]

private theorem centralizer_map (ws : List ℕ) (c : ℕ → ℕ) :
    ClassBound.centralizer ws (ws.map c) =
      (ws.map fun i => i ^ c i * (c i).factorial).prod := by
  induction ws with
  | nil => rfl
  | cons i ws ih =>
    simp only [List.map_cons, ClassBound.centralizer, ih, fact_eq, List.prod_cons]

/-- Extending a product of multiplicity factorials contributes factors 0! = 1. -/
private theorem factorial_prod_subset (m : Multiset ℕ) (s : Finset ℕ)
    (h : m.toFinset ⊆ s) :
    (∏ i ∈ m.toFinset, (m.count i).factorial) =
      ∏ i ∈ s, (m.count i).factorial := by
  apply Finset.prod_subset h
  intro i _ hi
  rw [Multiset.count_eq_zero_of_notMem (fun hm => hi (Multiset.mem_toFinset.mpr hm))]
  rfl

private theorem centralizer_product (ws : List ℕ) (m : Multiset ℕ)
    (hd : ws.Nodup) (hm : m.toFinset ⊆ ws.toFinset) :
    ClassBound.centralizer ws (ws.map fun i => m.count i) =
      m.prod * ∏ i ∈ m.toFinset, (m.count i).factorial := by
  rw [centralizer_map, ← List.prod_toFinset _ hd, Finset.prod_mul_distrib,
    ← Finset.prod_multiset_count_of_subset _ _ hm, factorial_prod_subset _ _ hm]

private theorem add_fixed_points (m : Multiset ℕ) (f : ℕ) (h : 1 ∉ m) :
    let p := m + Multiset.replicate f 1
    p.prod * (∏ i ∈ p.toFinset, (p.count i).factorial) =
      f.factorial * m.prod * ∏ i ∈ m.toFinset, (m.count i).factorial := by
  intro p
  have hsub : p.toFinset ⊆ insert 1 m.toFinset := by
    intro i hi
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp hi) with hi | hi
    · exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr hi)
    · exact Finset.mem_insert.mpr (Or.inl (Multiset.mem_replicate.mp hi).2)
  have hprod : p.prod = m.prod := by
    simp [p, Multiset.prod_add, Multiset.prod_replicate]
  have h1 : p.count 1 = f := by
    simp [p, Multiset.count_add, Multiset.count_eq_zero_of_notMem h]
  have ht : (∏ i ∈ m.toFinset, (p.count i).factorial) =
      ∏ i ∈ m.toFinset, (m.count i).factorial := by
    apply Finset.prod_congr rfl
    intro i hi
    have hne : 1 ≠ i := by
      intro he
      exact h (he ▸ Multiset.mem_toFinset.mp hi)
    simp [p, Multiset.count_add, Multiset.count_replicate, hne]
  have hone : 1 ∉ m.toFinset := fun h' => h (Multiset.mem_toFinset.mp h')
  rw [hprod, factorial_prod_subset _ _ hsub, Finset.prod_insert hone, h1, ht,
    ← Nat.mul_assoc, Nat.mul_comm m.prod f.factorial]

/-- The denominator in the permutation class formula includes all fixed points. -/
theorem z_idx {n : ℕ} (g : Perm (Fin n)) :
    ClassBound.z (idx g) =
      (n - g.cycleType.sum).factorial * g.cycleType.prod *
        ∏ i ∈ g.cycleType.toFinset, (g.cycleType.count i).factorial := by
  have hsub : g.partition.parts.toFinset ⊆ (weights n).toFinset :=
    fun _ hi => List.mem_toFinset.mpr (mem_weights_of_mem_parts (Multiset.mem_toFinset.mp hi))
  have hone : 1 ∉ g.cycleType := fun h => by
    have := Perm.two_le_of_mem_cycleType h
    omega
  rw [ClassBound.z, idx, List.length_map, weights_length,
    centralizer_product _ _ (weights_nodup n) hsub,
    Perm.parts_partition, Fintype.card_fin, ← Perm.sum_cycleType]
  exact add_fixed_points g.cycleType _ hone

/-- The fiber of the cycle index has exactly the size computed by the
integer implementation, including when the permutation has fixed points. -/
theorem card_fiber {n : Nat} {a : List Nat} (ha : a ∈ Grid.layer n n) :
    (Finset.univ.filter (fun g : Perm (Fin n) => idx g = a)).card =
      ClassBound.classSize n a := by
  obtain ⟨g, rfl⟩ := idx_surjective ha
  have h : (Finset.univ.filter fun x : Perm (Fin n) => idx x = idx g) =
      Finset.univ.filter (fun x : Perm (Fin n) => x.cycleType = g.cycleType) := by
    ext x
    simp only [Finset.mem_filter, idx_eq_iff]
  have hvalid : g.cycleType.sum ≤ Fintype.card (Fin n) ∧ ∀ i ∈ g.cycleType, 2 ≤ i :=
    ⟨Perm.sum_cycleType_le g, fun _ hi => Perm.two_le_of_mem_cycleType hi⟩
  rw [h, Perm.card_of_cycleType, ite_eq_left hvalid, Fintype.card_fin,
    ClassBound.classSize, fact_eq, z_idx]

/-- The class sizes in the grid add up to the full order of the symmetric group. -/
theorem class_mass (n : Nat) :
    ((Grid.layer n n).map (ClassBound.classSize n)).sum = fact n := by
  have h : Set.MapsTo (@idx n) (↑(Finset.univ : Finset (Perm (Fin n))))
      (↑(Grid.layer n n).toFinset) :=
    fun g _ => List.mem_toFinset.mpr (idx_mem g)
  rw [← List.sum_toFinset _ (Grid.nodup_layer n n)]
  refine Eq.trans ?_ ((Finset.card_eq_sum_card_fiberwise h).symm.trans ?_)
  · apply Finset.sum_congr rfl
    intro a ha
    exact (card_fiber (List.mem_toFinset.mp ha)).symm
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, fact_eq]

/-- Group a product of three class functions by the common cycle index.
No character formula is required for this rearrangement. -/
theorem group_sum (n : Nat) (X Y Z : List Nat → Int) :
    (∑ g : Perm (Fin n), X (idx g) * Y (idx g) * Z (idx g)) =
      ClassBound.numerator (Grid.layer n n) (ClassBound.classSize n) X Y Z := by
  have hm : ∀ g ∈ (Finset.univ : Finset (Perm (Fin n))), idx g ∈ (Grid.layer n n).toFinset :=
    fun g _ => List.mem_toFinset.mpr (idx_mem g)
  rw [← Finset.sum_fiberwise_of_maps_to hm, ClassBound.numerator,
    ← List.sum_toFinset _ (Grid.nodup_layer n n)]
  apply Finset.sum_congr rfl
  intro a ha
  have he :
      (∑ g : Perm (Fin n) with idx g = a, X (idx g) * Y (idx g) * Z (idx g)) =
      (∑ _g : Perm (Fin n) with idx _g = a, X a * Y a * Z a) := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  rw [he, Finset.sum_const, card_fiber (List.mem_toFinset.mp ha), nsmul_eq_mul]
  simp only [mul_assoc]

/-- Four blocks of n times the bit length of n suffice for the magnitude of
every partial sum once the class-size identity is available. -/
theorem symmetric_prefix_bits {n : Nat} {X Y Z : List Nat → Int}
    (j : Nat) (hn : 0 < n)
    (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    (hY : ∀ a ∈ Grid.layer n n, (Y a).natAbs ≤ fact n)
    (hZ : ∀ a ∈ Grid.layer n n, (Z a).natAbs ≤ fact n) :
    ClassBound.bits (ClassBound.numerator ((Grid.layer n n).take j)
        (ClassBound.classSize n) X Y Z).natAbs ≤ 4 * n * ClassBound.bits n :=
  ClassBound.prefix_bits j hn (class_mass n) hX hY hZ

end HookLean.Symmetric
