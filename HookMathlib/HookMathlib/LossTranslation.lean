import HookMathlib.RestrictionLR

/-!
# A translated straight shape has the same LR tableaux

Translate all cells of a Young diagram one step right and one step
down. Restricting to these cells gives a bijection of semistandard
tableaux, preserving content and the lattice condition by row counts.
-/

noncomputable section
namespace HookLean.Young.Loss

open TauCeti YoungDiagram Finset
variable {A D H B : YoungDiagram}

def offset (p : ℕ × ℕ) : ℕ × ℕ := (p.1+1,p.2+1)

theorem offset_injective : Function.Injective offset := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  simpa [offset] using h

structure Translated (A D H : YoungDiagram) : Prop where
  le : A ≤ D
  cells : D.cells \ A.cells = H.cells.image offset

namespace Translated

theorem skew_iff (h : Translated A D H) (i j : ℕ) :
    (i+1,j+1) ∈ D ∧ (i+1,j+1) ∉ A ↔ (i,j) ∈ H := by
  have hs : offset (i,j) ∈ D.cells \ A.cells ↔ (i,j) ∈ H.cells := by
    rw [h.cells]
    simp only [mem_image, offset_injective.eq_iff, exists_eq_right]
  simpa [offset] using hs

theorem no_top (h : Translated A D H) (j : ℕ) : (0,j) ∉ D.cells \ A.cells := by
  rw [h.cells]
  simp [offset]

theorem no_left (h : Translated A D H) (i : ℕ) : (i,0) ∉ D.cells \ A.cells := by
  rw [h.cells]
  simp [offset]

private def shrink (h : Translated A D H) (S : SkewSemistandardYoungTableau A D) :
    SkewSemistandardYoungTableau ⊥ H where
  entry i k := S (i+1) (k+1)
  le := bot_le
  row_weak' := by
    intro i k l hkl _ hl
    exact S.row_weak (Nat.succ_lt_succ hkl) ((h.skew_iff i l).mpr hl).1
  col_strict' := by
    intro i j k hij _ hj
    exact S.col_strict (Nat.succ_lt_succ hij)
      ((h.skew_iff i k).mpr (H.up_left_mem hij.le le_rfl hj)).2 ((h.skew_iff j k).mpr hj).1
  zeros_inner' := by intro i j hi; exact (notMem_bot _ hi).elim
  zeros' := by
    intro i k hi
    apply S.zeros_of_notMem_sdiff
    simpa [h.skew_iff] using hi

private def padEntry (T : SkewSemistandardYoungTableau ⊥ H) : ℕ → ℕ → ℕ
  | i+1, j+1 => T i j
  | _, _ => 0

private def expand (h : Translated A D H) (T : SkewSemistandardYoungTableau ⊥ H) :
    SkewSemistandardYoungTableau A D where
  entry := padEntry T
  le := h.le
  row_weak' := by
    intro i k l hkl ha hd
    have hsk : (i,k) ∈ D.cells \ A.cells :=
      mem_sdiff.mpr ⟨D.up_left_mem le_rfl hkl.le hd,ha⟩
    cases i with
    | zero => exact (h.no_top _ hsk).elim
    | succ i =>
      cases k with
      | zero => exact (h.no_left _ hsk).elim
      | succ k =>
        cases l with
        | zero => omega
        | succ l =>
          exact T.row_weak (Nat.lt_of_succ_lt_succ hkl) ((h.skew_iff i l).mp
            ⟨hd, fun h => ha (A.up_left_mem le_rfl hkl.le h)⟩)
  col_strict' := by
    intro i j k hij ha hd
    have hsk : (i,k) ∈ D.cells \ A.cells :=
      mem_sdiff.mpr ⟨D.up_left_mem hij.le le_rfl hd,ha⟩
    cases i with
    | zero => exact (h.no_top _ hsk).elim
    | succ i =>
      cases k with
      | zero => exact (h.no_left _ hsk).elim
      | succ k =>
        cases j with
        | zero => omega
        | succ j =>
          exact T.col_strict (Nat.lt_of_succ_lt_succ hij) (notMem_bot _) ((h.skew_iff j k).mp
            ⟨hd, fun h => ha (A.up_left_mem hij.le le_rfl h)⟩)
  zeros_inner' := by
    rintro (_|i) (_|k) ha <;> try rfl
    exact T.zeros (fun hm => ((h.skew_iff i k).mpr hm).2 ha)
  zeros' := by
    rintro (_|i) (_|k) hd <;> try rfl
    exact T.zeros (fun hm => hd ((h.skew_iff i k).mpr hm).1)

private theorem mem_interval (i j : ℕ) :
    j ∈ Ico (A.rowLen i) (D.rowLen i) ↔ (i,j) ∈ D.cells \ A.cells := by
  simp [mem_iff_lt_rowLen, and_comm]

private theorem row_zero (h : Translated A D H) (S : SkewSemistandardYoungTableau A D) (k : ℕ) :
    S.rowCount 0 k = 0 := by
  rw [S.rowCount_def, card_eq_zero, filter_eq_empty_iff]
  intro j hj
  exact (h.no_top j ((mem_interval _ _).mp hj)).elim

private theorem row_succ (h : Translated A D H)
    (S : SkewSemistandardYoungTableau A D) (T : SkewSemistandardYoungTableau ⊥ H)
    (he : ∀ i k, S (i+1) (k+1) = T i k) (i k : ℕ) :
    S.rowCount (i+1) k = T.rowCount i k := by
  rw [S.rowCount_def, T.rowCount_def]
  conv_rhs => rw [← card_image_of_injective _ Nat.succ_injective]
  congr 1
  ext j
  cases j with
  | zero =>
    simp only [mem_filter, mem_interval, h.no_left (i+1), false_and]
    simp
  | succ j =>
    simp only [mem_image, Nat.succ.injEq, exists_eq_right, mem_filter, mem_interval,
      mem_sdiff, mem_cells, h.skew_iff, notMem_bot, not_false_eq_true, and_true, he]

private theorem lr_iff (h : Translated A D H)
    (S : SkewSemistandardYoungTableau A D) (T : SkewSemistandardYoungTableau ⊥ H)
    (he : ∀ i k, S (i+1) (k+1) = T i k) :
    (⇑S.content = B.rowLen ∧ S.readingWord.IsLatticeWord) ↔
      (⇑T.content = B.rowLen ∧ T.readingWord.IsLatticeWord) := by
  have hs (x k : ℕ) : ∑ i ∈ range (x+1), S.rowCount i k = ∑ i ∈ range x, T.rowCount i k := by
    rw [sum_range_succ', h.row_zero, add_zero]
    exact sum_congr rfl fun i _ => h.row_succ S T he i k
  have hcont : ⇑S.content = ⇑T.content := by
    funext k
    let x := max (D.colLen 0) (H.colLen 0)
    rw [← S.sum_range_rowCount_eq_content k (show D.colLen 0 ≤ x+1 by unfold x; omega),
      ← T.sum_range_rowCount_eq_content k (le_max_right (D.colLen 0) _), hs]
  rw [hcont, S.isLatticeWord_readingWord_iff, T.isLatticeWord_readingWord_iff]
  apply and_congr_right'
  constructor
  · intro ht k x
    simpa only [hs] using ht k (x+1)
  · intro ht k x
    cases x with
    | zero => simp [h.row_zero]
    | succ x => rw [hs, hs]; exact ht k x

/-- Translation preserves precisely the admissible tableaux. -/
def lrEquiv (h : Translated A D H) (B : YoungDiagram) :
    LRTableau A D B ≃ LRTableau ⊥ H B where
  toFun x := ⟨h.shrink x.val, (h.lr_iff _ _ (fun _ _ => rfl)).mp x.property⟩
  invFun x := ⟨h.expand x.val, (h.lr_iff _ _ (fun _ _ => rfl)).mpr x.property⟩
  left_inv x := by
    apply Subtype.ext
    apply SkewSemistandardYoungTableau.ext
    rintro (_|i) (_|k)
    · exact (x.val.zeros_of_notMem_sdiff (h.no_top _)).symm
    · exact (x.val.zeros_of_notMem_sdiff (h.no_top _)).symm
    · exact (x.val.zeros_of_notMem_sdiff (h.no_left _)).symm
    · rfl
  right_inv _ := Subtype.ext (SkewSemistandardYoungTableau.ext fun _ _ => rfl)

end Translated
end HookLean.Young.Loss
