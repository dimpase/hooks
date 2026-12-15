import HookMathlib.RestrictionGeometry

/-!
# Cutting prescribed terminal segments

The gaps guarantee that all shortened rows and columns are still weakly
decreasing and reach the square. The diagram satisfying these simultaneous
bounds removes exactly the prescribed lengths. This gives existence and
uniqueness for the intermediate shapes in iterated Pieri.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

variable {r n m : ℕ} {D A : YoungDiagram} {l : Side r → ℕ}

private def lengthAt (D : YoungDiagram) (b : Bool) (i : ℕ) :=
  if b then D.colLen i else D.rowLen i

private def limit (D : YoungDiagram) (l : Side r → ℕ) (b : Bool) (i : ℕ) :=
  if h : i < r then lengthAt D b i - l (b,⟨i,h⟩) else lengthAt D b i

private theorem limit_le (D : YoungDiagram) (l : Side r → ℕ) (b : Bool) (i : ℕ) :
    limit D l b i ≤ lengthAt D b i := by
  unfold limit
  split <;> omega

private theorem limit_anti (hl : ∀ p, l p ≤ gap D p) (b : Bool) :
    Antitone (limit D l b) := by
  apply antitone_nat_of_succ_le
  intro i
  apply (limit_le D l b _).trans
  have ha : lengthAt D b (i+1) ≤ lengthAt D b i := by
    unfold lengthAt
    split
    · exact D.colLen_anti _ _ (by omega)
    · exact D.rowLen_anti _ _ (by omega)
  unfold limit
  split
  · rename_i hi
    have h : l (b,⟨i,hi⟩) ≤ lengthAt D b i - r - (lengthAt D b (i+1) - r) :=
      hl (b,⟨i,hi⟩)
    omega
  · exact ha

/-- Remove the indicated number of boxes from each top row and leftmost column. -/
def cut (D : YoungDiagram) (l : Side r → ℕ) (hl : ∀ p, l p ≤ gap D p) : YoungDiagram where
  cells := D.cells.filter fun c => c.2 < limit D l false c.1 ∧ c.1 < limit D l true c.2
  isLowerSet := by
    rintro ⟨i,k⟩ ⟨i',k'⟩ h h'
    obtain ⟨hD,hr,hc⟩ := mem_filter.mp h'
    exact mem_filter.mpr ⟨D.isLowerSet h hD, (lt_of_le_of_lt h.2 hr).trans_le
      (limit_anti hl false h.1), (lt_of_le_of_lt h.1 hc).trans_le (limit_anti hl true h.2)⟩

theorem cut_le (hl : ∀ p, l p ≤ gap D p) : cut D l hl ≤ D :=
  fun _ h => (mem_filter.mp h).1

private theorem lt_limit (hD : D.durfeeSize = r) (hl : ∀ p, l p ≤ gap D p)
    {i k : ℕ} {b : Bool} (hi : i < r) (hk : i < lengthAt D b k) : i < limit D l b k := by
  unfold limit
  split
  · rename_i h
    have hr : r ≤ lengthAt D b k := rank_le_line hD (b,⟨k,h⟩)
    have he : l (b,⟨k,h⟩) ≤ lengthAt D b k - r :=
      (hl _).trans (gap_le_extension D _)
    omega
  · exact hk

theorem line_cut (hD : D.durfeeSize = r) (hl : ∀ p, l p ≤ gap D p) (p : Side r) :
    line (cut D l hl) p = line D p - l p := by
  rcases p with ⟨_|_, i⟩
  · change (cut D l hl).rowLen i = D.rowLen i - l (false,i)
    have he : limit D l false i = D.rowLen i - l (false,i) := by
      rw [limit, dite_eq_left i.isLt]; rfl
    rw [← he]
    refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_iff_lt_rowLen]
    constructor
    · intro h
      exact (mem_filter.mp h).2.1
    · intro h
      have hc := mem_iff_lt_rowLen.mpr (show k < D.rowLen i from h.trans_le (limit_le D l false i))
      exact mem_filter.mpr ⟨hc, h, lt_limit hD hl (b := true) i.isLt (mem_iff_lt_colLen.mp hc)⟩
  · change (cut D l hl).colLen i = D.colLen i - l (true,i)
    have he : limit D l true i = D.colLen i - l (true,i) := by
      rw [limit, dite_eq_left i.isLt]; rfl
    rw [← he]
    refine eq_of_forall_lt_iff fun k => ?_
    rw [← mem_iff_lt_colLen]
    constructor
    · intro h
      exact (mem_filter.mp h).2.2
    · intro h
      have hc := mem_iff_lt_colLen.mpr (show k < D.colLen i from h.trans_le (limit_le D l true i))
      exact mem_filter.mpr ⟨hc, lt_limit hD hl (b := false) i.isLt (mem_iff_lt_rowLen.mp hc), h⟩

theorem removed_cut (hD : D.durfeeSize = r) (hl : ∀ p, l p ≤ gap D p) (p : Side r) :
    removed D (cut D l hl) p = l p := by
  rw [removed, line_cut hD hl]
  have h : l p ≤ line D p := ((hl p).trans (gap_le_extension D p)).trans (Nat.sub_le _ _)
  omega

theorem within_cut (hD : D.durfeeSize = r) (hl : ∀ p, l p ≤ gap D p) :
    Within r D (cut D l hl) :=
  ⟨hD, cut_le hl, fun p => (removed_cut hD hl p).trans_le (hl p)⟩

theorem card_cut (hD : D.durfeeSize = r) (hl : ∀ p, l p ≤ gap D p) :
    (cut D l hl).card + ∑ p, l p = D.card := by
  simpa only [removed_cut hD hl] using (within_cut hD hl).total

theorem Within.cut_removed (h : Within r D A) :
    cut D (removed D A) h.small = A := by
  refine eq_of_line_eq (within_cut h.rank h.small).inner_rank h.inner_rank fun p => ?_
  rw [line_cut h.rank, removed]
  have := line_mono h.le p
  omega

theorem Within.le_cut (h : Within r D A) (hl : ∀ p, l p ≤ gap D p)
    (hle : ∀ p, l p ≤ removed D A p) : A ≤ cut D l hl := by
  refine le_of_line_le h.inner_rank fun p => ?_
  rw [line_cut h.rank]
  have hp := hle p
  have := line_mono h.le p
  unfold removed at hp
  omega

end HookLean.Young
