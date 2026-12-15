import HookMathlib.Lengthen
import HookMathlib.Staircase
import HookMathlib.RestrictionFlows

/-!
# Simultaneous enlargement (Lemma 8.1)

Use the rows rL, …, L with L = a+r in both directions. Only the arm
of the tested hook increases. The map is injective even on pairs for
which the original diagrams have different ranks.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram HookLean.Semigroup

variable {r a n : ℕ}

abbrev extra (r a : ℕ) := ((stairEnds r (a+r)).outside false).card

def steps (r a : ℕ) : Nat.Partition (extra r a) :=
  ((stairEnds r (a+r)).outside false).toPartition rfl

theorem steps_row (a : ℕ) (i : Fin r) :
    (ofPartition (steps r a)).rowLen i = (r-i.val)*(a+r) := by
  rw [steps, ofPartition_toPartition, Ends.outside, rowLen_ofRowLensFin]
  rfl

theorem steps_end (r a : ℕ) : (ofPartition (steps r a)).rowLen r = 0 := by
  rw [steps, ofPartition_toPartition, Ends.outside, rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]

theorem steps_rank {μ : n.Partition} (h : rank μ ≤ r) (a : ℕ) :
    rank (plus μ (steps r a)) = r := by
  refine rank_plus_eq h (steps_end r a) fun i => ?_
  rw [steps_row, show r-i.val = r-(i.val+1)+1 by omega, Nat.succ_mul]
  omega

theorem steps_gap {μ : n.Partition} (h : rank μ ≤ r) (a : ℕ) (i : Fin r) :
    a ≤ gap (ofPartition (plus μ (steps r a))) (false,i) := by
  rw [gap_eq (steps_rank h a)]
  simp only [nextEnd, extension, line, Bool.false_eq_true, ↓reduceIte]
  rw [adds_plus μ (steps r a) i, steps_row, show r-i.val = r-(i.val+1)+1 by omega, Nat.succ_mul]
  split
  · rename_i hi
    rw [adds_plus μ (steps r a) (i.val+1), steps_row a ⟨_,hi⟩]
    dsimp only
    have := (ofPartition μ).rowLen_anti i (i.val+1) (by omega)
    omega
  · omega

def enlarge (r a : ℕ) (μ : n.Partition) : Nat.Partition (n + extra r a + extra r a) :=
  addCols (plus μ (steps r a)) (steps r a)

theorem enlarge_injective (r a : ℕ) : Function.Injective (enlarge (n := n) r a) :=
  (addCols_injective _).comp (plus_injective _)

theorem enlarge_separated {μ : n.Partition} (h : rank μ ≤ r) (a : ℕ) :
    Separated r a (enlarge r a μ) := by
  have h₁ := steps_rank h a
  have h₂ : rank (plus μ (steps r a)).conjugate ≤ r := by rw [rank_conjugate, h₁]
  have h₃ : rank (enlarge r a μ) = r := by
    rw [enlarge, addCols, rank_conjugate, steps_rank h₂]
  refine ⟨h₃, ?_⟩
  rintro ⟨b,i⟩
  cases b
  · rw [enlarge, row_gap_eq h₁ (steps_end r a) h₃]
    exact steps_gap h a i
  · simpa only [enlarge, addCols, ofPartition_conjugate, gap, extension, line, colLen_transpose,
      Bool.false_eq_true, ↓reduceIte] using steps_gap h₂ a i

theorem enlarge_mono (μ ν : n.Partition) (ha : a < n) (r : ℕ) :
    kronecker μ ν (hookPartition n a ha) ≤ kronecker (enlarge r a μ) (enlarge r a ν)
      (hookPartition (n + extra r a + extra r a) a (by omega)) :=
  (lengthen_rows μ ν ha (steps r a)).trans (lengthen_cols _ _ _ (steps r a))

/-- Arbitrary pairs are bounded by a flow count of the same degree.
Zero divergence detects precisely when the original pair agrees. -/
theorem upper_by_flow {μ ν : n.Partition} (ha : a < n) (hμ : rank μ ≤ r) (hν : rank ν ≤ r) :
    ∃ δ : Side r → ℤ, (δ = 0 ↔ μ = ν) ∧
      kronecker μ ν (hookPartition n a ha) ≤ Nat.card (Flow r a δ) := by
  have sμ := enlarge_separated hμ a
  have sν := enlarge_separated hν a
  refine ⟨delta r (enlarge r a μ) (enlarge r a ν), ?_, ?_⟩
  · rw [delta_zero_iff _ _ sμ.rank sν.rank, (enlarge_injective r a).eq_iff]
  · exact (enlarge_mono μ ν ha r).trans_eq (hook_flow _ _ _ sμ sν)

end HookLean.Young
