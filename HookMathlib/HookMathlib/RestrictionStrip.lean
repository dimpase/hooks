import HookMathlib.RestrictionGeometry
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Pieri

/-!
# Pieri strips in an interval of separated diagrams

Below the square there is at most one removed cell in each row. To its
right there is at most one removed cell in each column. The remaining
strip inequalities are exactly the capacities on individual segments.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {r : ℕ} {A B D : YoungDiagram}

/-- A horizontal strip for a trivial character, vertical for a sign character. -/
def Strip (b : Bool) (B A : YoungDiagram) : Prop :=
  if b then B.IsVerticalStrip A else B.InterlacedBy A

theorem Strip.le {b : Bool} (h : Strip b B A) : A ≤ B := by
  unfold Strip at h
  split at h
  · exact h.le
  · exact h.le

theorem Within.next_col (h : Within r D A) {i : ℕ} (hi : i < r) :
    D.colLen (i+1) ≤ A.colLen i := by
  have he : D.colLen i - A.colLen i ≤ D.colLen i - r - (D.colLen (i+1) - r) :=
    h.small (true,⟨i,hi⟩)
  have ha : r ≤ A.colLen i := h.inner_line (true,⟨i,hi⟩)
  have hd := D.colLen_anti i (i+1) (by omega)
  omega

theorem Within.below (h : Within r D A) {k : ℕ} (hk : r ≤ k) :
    D.rowLen k ≤ A.rowLen k + 1 := by
  by_contra! he
  have hd := mem_iff_lt_rowLen.mpr he
  have hi : A.rowLen k < r := by
    by_contra! hi
    exact mk_notMem_of_durfeeSize_le (h.rank.trans_le hk)
      (h.rank.trans_le (hi.trans (Nat.le_succ _))) hd
  have hcell := mem_iff_lt_colLen.mpr ((mem_iff_lt_colLen.mp hd).trans_le (h.next_col hi))
  exact (lt_irrefl _) (mem_iff_lt_rowLen.mp hcell)

theorem Within.vertical_iff (h : Within r D A) (hab : A ≤ B) (hbd : B ≤ D) :
    B.IsVerticalStrip A ↔ ∀ i : Fin r, removed B A (false,i) ≤ 1 := by
  constructor
  · intro hs i
    have := hs.rowLen_le_succ i
    change B.rowLen i - A.rowLen i ≤ 1
    omega
  · intro hs
    refine isVerticalStrip_iff.mpr fun k => ⟨rowLen_le_of_le hab _, ?_⟩
    by_cases hk : k < r
    · have : B.rowLen k - A.rowLen k ≤ 1 := hs ⟨k,hk⟩
      omega
    · exact (rowLen_le_of_le hbd _).trans (h.below (by omega))

theorem Within.horizontal_iff (h : Within r D A) (hab : A ≤ B) (hbd : B ≤ D) :
    B.InterlacedBy A ↔ ∀ i : Fin r, removed B A (true,i) ≤ 1 := by
  have ht := h.transpose.vertical_iff (transpose_le_iff.mpr hab) (transpose_le_iff.mpr hbd)
  rw [isVerticalStrip_iff_interlacedBy_transpose, transpose_transpose, transpose_transpose] at ht
  simpa only [removed, line, Bool.false_eq_true, ↓reduceIte, rowLen_transpose] using ht

theorem Within.strip_iff (h : Within r D A) (hab : A ≤ B) (hbd : B ≤ D) (b : Bool) :
    Strip b B A ↔ ∀ p : Side r, p.1 ≠ b → removed B A p ≤ 1 := by
  cases b <;> simp [Strip, -interlacedBy_iff, -isVerticalStrip_iff, h.horizontal_iff hab hbd,
    h.vertical_iff hab hbd, Prod.forall]

end HookLean.Young
