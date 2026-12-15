import HookMathlib.Lengthen

/-!
# The maximum hook multiplicity at fixed rank bound

The maximum ranges over all ordered pairs of ranks at most r. For
positive rank bounds the domain contains a pair of multiplicity one.
The sign symmetry reduces all estimates to the shorter leg.
-/

noncomputable section
namespace HookLean.Young
open Finset YoungDiagram TauCeti
open HookLean.Semigroup

variable {r n a m b : ℕ}

def admissiblePairs (r n : ℕ) : Finset (n.Partition × n.Partition) :=
  univ.filter fun p => rank p.1 ≤ r ∧ rank p.2 ≤ r

def hookMax (r n a : ℕ) (ha : a < n) :=
  (admissiblePairs r n).sup fun p => kronecker p.1 p.2 (hookPartition n a ha)

theorem le_hookMax (ha : a < n) {μ ν : n.Partition} (hμ : rank μ ≤ r) (hν : rank ν ≤ r) :
    kronecker μ ν (hookPartition n a ha) ≤ hookMax r n a ha :=
  le_sup (f := fun p : n.Partition × n.Partition => kronecker p.1 p.2 (hookPartition n a ha))
    (b := (μ,ν)) (mem_filter.mpr ⟨mem_univ _, hμ, hν⟩)

theorem hookMax_le (ha : a < n)
    (h : ∀ μ ν : n.Partition, rank μ ≤ r → rank ν ≤ r →
      kronecker μ ν (hookPartition n a ha) ≤ b) :
    hookMax r n a ha ≤ b := by
  rw [hookMax, Finset.sup_le_iff]
  rintro ⟨μ,ν⟩ hp
  exact h μ ν (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2

theorem hookMax_attained (hr : 0 < r) (ha : a < n) :
    ∃ μ ν : n.Partition, rank μ ≤ r ∧ rank ν ≤ r ∧
      hookMax r n a ha = kronecker μ ν (hookPartition n a ha) := by
  have hn : (admissiblePairs r n).Nonempty := by
    refine ⟨(hookPartition n a ha,hookPartition n a ha), ?_⟩
    simp [admissiblePairs, show 1 ≤ r by omega]
  obtain ⟨⟨μ,ν⟩,hp,he⟩ := exists_mem_eq_sup _ hn (fun p =>
    kronecker p.1 p.2 (hookPartition n a ha))
  exact ⟨μ,ν,(mem_filter.mp hp).2.1,(mem_filter.mp hp).2.2,he⟩

theorem hookMax_pos (hr : 0 < r) (ha : a < n) : 0 < hookMax r n a ha := by
  have hn : 0 < n := by omega
  have hl := le_hookMax ha (r := r) (μ := hookPartition n 0 hn) (ν := hookPartition n a ha)
    (by rw [rank_hook]; exact hr) (by rw [rank_hook]; exact hr)
  rw [kronecker_rotate, kronecker_hook_zero, ite_eq_left rfl] at hl
  exact hl

theorem hookMax_reverse (r : ℕ) (ha : a < n) :
    hookMax r n a ha = hookMax r n (n-1-a) (by omega) := by
  apply le_antisymm
  · refine hookMax_le _ fun μ ν hμ hν => ?_
    rw [kronecker_hook_reverse]
    exact le_hookMax _ hμ (by rwa [rank_conjugate])
  · refine hookMax_le _ fun μ ν hμ hν => ?_
    rw [kronecker_hook_reverse]
    simp only [show n-1-(n-1-a) = a by omega]
    exact le_hookMax _ hμ (by rwa [rank_conjugate])

def shorter (n a : ℕ) := min a (n-1-a)

theorem shorter_lt (ha : a < n) : shorter n a < n := lt_of_le_of_lt (min_le_left ..) ha

theorem shorter_le (ha : a < n) : 2 * shorter n a + 1 ≤ n := by unfold shorter; omega

def signPartner (ν : n.Partition) (a : ℕ) :=
  if a ≤ n-1-a then ν else ν.conjugate

@[simp] theorem rank_signPartner (ν : n.Partition) (a : ℕ) : rank (signPartner ν a) = rank ν := by
  unfold signPartner
  split <;> simp

theorem hook_shorter (μ ν : n.Partition) (ha : a < n) :
    kronecker μ ν (hookPartition n a ha) =
      kronecker μ (signPartner ν a) (hookPartition n (shorter n a) (shorter_lt ha)) := by
  unfold signPartner
  split
  next h => simp only [shorter, min_eq_left h]
  next h => simpa only [shorter, min_eq_right (le_of_not_ge h)] using kronecker_hook_reverse μ ν ha

theorem hookMax_shorter (r : ℕ) (ha : a < n) :
    hookMax r n a ha = hookMax r n (shorter n a) (shorter_lt ha) := by
  by_cases h : a ≤ n-1-a
  · simp only [shorter, min_eq_left h]
  · simpa only [shorter, min_eq_right (le_of_not_ge h)] using hookMax_reverse r ha

theorem hookMax_arm (hr : 0 < r) (ha : a < n) (hn : n ≤ m) :
    hookMax r n a ha ≤ hookMax r m a (by omega) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  refine hookMax_le _ fun μ ν hμ hν => ?_
  have ht : (ofPartition (Nat.Partition.indiscrete t)).rowLen r = 0 := by
    rw [row_indiscrete, ite_eq_right (by omega)]
  exact (lengthen_rows μ ν ha (Nat.Partition.indiscrete t)).trans
    (le_hookMax _ (rank_plus_le hμ ht) (rank_plus_le hν ht))

/-- The lower bound transfers independently along either arm or leg. -/
theorem hookMax_mono (hr : 0 < r) (ha : a < n) (hb : b < m)
    (hleg : a ≤ b) (harm : n-a ≤ m-b) :
    hookMax r n a ha ≤ hookMax r m b hb := by
  have h : n+(b-a) ≤ m := by omega
  apply le_trans _ (hookMax_arm hr (show b < n+(b-a) by omega) h)
  rw [hookMax_reverse r ha, hookMax_reverse r (show b < n+(b-a) by omega)]
  simp only [show n+(b-a)-1-b = n-1-a by omega]
  exact hookMax_arm hr _ (by omega)

end HookLean.Young
