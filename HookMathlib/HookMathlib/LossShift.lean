import HookMathlib.LossDefs
import HookMathlib.RestrictionLR

/-!
# The one-column overlap

In a Littlewood--Richardson tableau the entire first row is filled
with zeroes. Shifting that row to the right in both diagrams leaves
the entry function unchanged, since it vanishes off the skew shape.
It also preserves every row count and hence the lattice-word condition.

If the first row exhausts the available zeroes, every lower skew entry
is positive. Shifting back then preserves column strictness, giving the
reverse injection needed for the odd-degree equality.
-/

noncomputable section
namespace HookLean.Young.Loss

open TauCeti YoungDiagram Finset
variable {A D A' D' B : YoungDiagram} {n m j : ℕ}

private theorem top_zero (T : LRTableau A D B) (k : ℕ) : T.val 0 k = 0 :=
  Nat.eq_zero_of_le_zero (T.entry_le 0 k)

/-- All the zeroes have already been used by the top row. -/
private theorem lower_pos (T : LRTableau A D B) (hb : B.rowLen 0 ≤ D.rowLen 0 - A.rowLen 0)
    (i k : ℕ) (ha : (i+1,k) ∉ A) (hd : (i+1,k) ∈ D) : 0 < T.val (i+1) k := by
  by_contra hp
  have he := Nat.eq_zero_of_not_pos hp
  have hrow : 0 < T.val.rowCount (i+1) 0 := by
    rw [T.val.rowCount_def]
    refine card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,mem_iff_lt_rowLen.mp hd⟩,he⟩⟩
    exact le_of_not_gt (mt mem_iff_lt_rowLen.mpr ha)
  have htop : T.val.rowCount 0 0 = D.rowLen 0 - A.rowLen 0 := by
    simpa using T.sum_range_rowCount_of_lt (show 0 < 1 by decide)
  let N := D.colLen 0 + i + 2
  have hsub : ({0,i+1} : Finset ℕ) ⊆ range N := by
    intro r hr
    simp only [mem_insert, mem_singleton] at hr
    rw [mem_range]
    unfold N
    omega
  have hsum := sum_le_sum_of_subset (f := fun r => T.val.rowCount r 0) hsub
  rw [sum_pair (Nat.succ_ne_zero i).symm, T.val.sum_range_rowCount_eq_content 0
    (show D.colLen 0 ≤ N by unfold N; omega), htop, congrFun T.property.1 0] at hsum
  change 0 < T.val.rowCount i.succ 0 at hrow
  omega

private def transport (T : LRTableau A D B) (hle : A' ≤ D')
    (hA : ∀ i, A'.rowLen (i+1) = A.rowLen (i+1))
    (hD : ∀ i, D'.rowLen (i+1) = D.rowLen (i+1))
    (h0 : D'.rowLen 0 - A'.rowLen 0 = D.rowLen 0 - A.rowLen 0)
    (hc : ∀ i k, (0,k) ∉ A' → (i+1,k) ∈ D' → 0 < T.val (i+1) k) :
    LRTableau A' D' B := by
  let S : SkewSemistandardYoungTableau A' D' := {
    entry := T.val
    le := hle
    row_weak' := by
      intro i k l hkl ha hd
      cases i with
      | zero => simp [top_zero]
      | succ i =>
        apply T.val.row_weak hkl
        simpa [mem_iff_lt_rowLen,hD] using hd
    col_strict' := by
      intro r i k hri ha hd
      cases i with
      | zero => omega
      | succ i =>
        cases r with
        | zero => rw [top_zero]; exact hc i k ha hd
        | succ r =>
          apply T.val.col_strict hri
          · simpa [mem_iff_lt_rowLen,hA] using ha
          · simpa [mem_iff_lt_rowLen,hD] using hd
    zeros_inner' := by
      intro i k ha
      cases i with
      | zero => exact top_zero T _
      | succ i => exact T.val.zeros_of_mem_inner (by simpa [mem_iff_lt_rowLen,hA] using ha)
    zeros' := by
      intro i k hd
      cases i with
      | zero => exact top_zero T _
      | succ i => exact T.val.zeros (by simpa [mem_iff_lt_rowLen,hD] using hd) }
  have hentry (i k : ℕ) : S i k = T.val i k := rfl
  have hcount (i k : ℕ) : S.rowCount i k = T.val.rowCount i k := by
    rw [S.rowCount_def, T.val.rowCount_def]
    cases i with
    | zero =>
      by_cases hk : 0 = k
      · subst k
        simp [hentry,top_zero,h0]
      · simp [hentry,top_zero,hk]
    | succ i => simp only [hA,hD,hentry]
  refine ⟨S, ?_, ?_⟩
  · funext k
    rw [← congrFun T.property.1 k, ← S.sum_range_rowCount_eq_content k
      (le_max_left (D'.colLen 0) (D.colLen 0)), ← T.val.sum_range_rowCount_eq_content k
      (le_max_right (D'.colLen 0) (D.colLen 0))]
    exact sum_congr rfl fun i _ => hcount i k
  · rw [S.isLatticeWord_readingWord_iff]
    simp only [hcount]
    exact T.val.isLatticeWord_readingWord_iff.mp T.property.2

private theorem shifted_le (hD : Shifted D D') (hA : Shifted A A') : A' ≤ D' ↔ A ≤ D := by
  rw [le_iff_forall_rowLen_le, le_iff_forall_rowLen_le]
  apply forall_congr'
  rintro (_|i) <;> simp [hD.1,hD.2,hA.1,hA.2]

private def moveRight (hD : Shifted D D') (hA : Shifted A A') (T : LRTableau A D B) :
    LRTableau A' D' B :=
  transport T ((shifted_le hD hA).mpr T.val.le) hA.2 hD.2 (by simp [hD.1,hA.1]) (by
    intro i k ha hd
    have ha' : (0,k) ∉ A := by
      simp only [mem_iff_lt_rowLen,hA.1] at ha ⊢
      omega
    have hd' : (i+1,k) ∈ D := by simpa [mem_iff_lt_rowLen,hD.2] using hd
    exact (Nat.zero_le _).trans_lt (T.val.col_strict (Nat.succ_pos i) ha' hd'))

private def moveLeft (hD : Shifted D D') (hA : Shifted A A')
    (hb : B.rowLen 0 ≤ D.rowLen 0 - A.rowLen 0) (T : LRTableau A' D' B) :
    LRTableau A D B :=
  transport T ((shifted_le hD hA).mp T.val.le) (fun i => (hA.2 i).symm)
    (fun i => (hD.2 i).symm) (by simp [hD.1,hA.1]) (by
      intro i k ha hd
      apply lower_pos T (by simpa [hD.1,hA.1] using hb)
      · have h : (i+1,k) ∉ A := fun h => ha (A.up_left_mem (Nat.zero_le _) le_rfl h)
        simpa [mem_iff_lt_rowLen,hA.2] using h
      · simpa [mem_iff_lt_rowLen,hD.2] using hd)

theorem lr_shift_le {μ : n.Partition} {α : m.Partition} {μ' : (n+1).Partition}
    {α' : (m+1).Partition} (hμ : Shifted (ofPartition μ) (ofPartition μ'))
    (hα : Shifted (ofPartition α) (ofPartition α')) (β : j.Partition) :
    lr μ α β ≤ lr μ' α' β := by
  apply Nat.card_le_card_of_injective (moveRight hμ hα)
  intro T U h
  refine Subtype.ext (SkewSemistandardYoungTableau.ext fun i k => ?_)
  exact congrArg (fun t : LRTableau (ofPartition α') (ofPartition μ') (ofPartition β) =>
    t.val i k) h

theorem lr_shift_eq {μ : n.Partition} {α : m.Partition} {μ' : (n+1).Partition}
    {α' : (m+1).Partition} (hμ : Shifted (ofPartition μ) (ofPartition μ'))
    (hα : Shifted (ofPartition α) (ofPartition α')) (β : j.Partition)
    (hβ : (ofPartition β).rowLen 0 ≤ (ofPartition μ).rowLen 0 - (ofPartition α).rowLen 0) :
    lr μ α β = lr μ' α' β := by
  apply Nat.card_congr
  exact ⟨moveRight hμ hα, moveLeft hμ hα hβ,
    fun _ => Subtype.ext (SkewSemistandardYoungTableau.ext fun _ _ => rfl),
    fun _ => Subtype.ext (SkewSemistandardYoungTableau.ext fun _ _ => rfl)⟩

end HookLean.Young.Loss
