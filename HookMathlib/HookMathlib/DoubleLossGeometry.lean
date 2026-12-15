import HookMathlib.Ends
import HookMathlib.LossDefs

/-!
# Valid rank-two removals at the first excessive margin

For each of the two sides a proposed removal must leave the second
segment nonnegative and the two remaining lengths weakly decreasing.
When gaps are at least `m` and removals are at most `m+1`, this fails
precisely at an invalid margin on a gap equal to `m`.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram

variable {m n : ℕ} {A D : YoungDiagram} {l : Side 2 → ℕ}

theorem line_anti (D : YoungDiagram) (b : Bool) : line D (b,(1 : Fin 2)) ≤ line D (b,(0 : Fin 2)) := by
  cases b
  · exact D.rowLen_anti 0 1 (by decide)
  · exact D.colLen_anti 0 1 (by decide)

theorem first_gap (hD : D.durfeeSize = 2) (b : Bool) :
    gap D (b,(0 : Fin 2)) = line D (b,(0 : Fin 2)) - line D (b,(1 : Fin 2)) := by
  rw [gap_eq hD]
  change (line D (b,(0 : Fin 2)) - 2) - (line D (b,(1 : Fin 2)) - 2) = _
  have := rank_le_line hD (b,1)
  omega

theorem second_gap (hD : D.durfeeSize = 2) (b : Bool) :
    gap D (b,(1 : Fin 2)) = line D (b,(1 : Fin 2)) - 2 := by
  rw [gap_eq hD]
  exact Nat.sub_zero _

/-- An inner diagram preserving the square and satisfying the half-size bounds. -/
structure Intact (m : ℕ) (D A : YoungDiagram) : Prop where
  outer : D.durfeeSize = 2
  inner : A.durfeeSize = 2
  le : A ≤ D
  small : ∀ p : Side 2, removed D A p ≤ m+1

/-- Exactly the inequalities for an inner diagram keeping its square. -/
def Fits (D : YoungDiagram) (l : Side 2 → ℕ) :=
  ∀ b, l (b,1) ≤ gap D (b,(1 : Fin 2)) ∧
       l (b,0) ≤ gap D (b,(0 : Fin 2)) + l (b,1)

theorem Intact.fits (h : Intact m D A) : Fits D (removed D A) := by
  intro b
  rw [first_gap h.outer, second_gap h.outer]
  have ha := line_anti A b
  have hd := line_anti D b
  have h₀ := line_mono h.le (b,(0 : Fin 2))
  have h₁ := line_mono h.le (b,(1 : Fin 2))
  have hr := rank_le_line h.inner (b,1)
  unfold removed
  omega

theorem Fits.bounds (hf : Fits D l) (hD : D.durfeeSize = 2) (b : Bool) :
    l (b,1) ≤ extension D (b,(1 : Fin 2)) ∧ l (b,0) ≤ extension D (b,(0 : Fin 2)) ∧
    extension D (b,(1 : Fin 2)) - l (b,1) ≤ extension D (b,(0 : Fin 2)) - l (b,0) := by
  have he := hf b
  rw [first_gap hD, second_gap hD] at he
  have := line_anti D b
  have := rank_le_line hD (b,1)
  unfold extension
  omega

theorem Fits.ext_le (hf : Fits D l) (hD : D.durfeeSize = 2) (p : Side 2) :
    l p ≤ extension D p := by
  rcases p with ⟨b,i⟩
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact (hf.bounds hD b).2.1
  · exact (hf.bounds hD b).1

/-- Construct the unique rank-two diagram with the four specified removals. -/
theorem Fits.exists_inner (hf : Fits D l) (hD : D.durfeeSize = 2) (hl : ∀ p, l p ≤ m+1) :
    ∃ A, Intact m D A ∧ ∀ p : Side 2, removed D A p = l p := by
  let E : Ends 2 :=
    ⟨fun p => extension D p - l p, by
      intro b i k hik
      rcases eq_or_lt_of_le hik with rfl | h
      · exact le_rfl
      · have hi : i = 0 := by omega
        have hk : k = 1 := by omega
        subst i k
        exact (hf.bounds hD b).2.2⟩
  have he (p : Side 2) : line E.diagram p + l p = line D p := by
    rw [Ends.line_eq]
    change 2 + (extension D p - l p) + l p = _
    rw [add_assoc, Nat.sub_add_cancel (hf.ext_le hD p)]
    exact Nat.add_sub_of_le (rank_le_line hD p)
  have hg (p : Side 2) : removed D E.diagram p = l p := by
    rw [removed, ← he]
    omega
  exact ⟨E.diagram, ⟨hD, E.rank_diagram, le_of_line_le E.rank_diagram
    (fun p => (Nat.le_add_right _ _).trans_eq (he p)), fun p => (hg p).trans_le (hl p)⟩,hg⟩

theorem fits_iff (hg : ∀ p : Side 2, m ≤ gap D p) (hl : ∀ p, l p ≤ m+1) :
    Fits D l ↔ ¬∃ p, gap D p = m ∧ Invalid m p l := by
  constructor
  · rintro hf ⟨⟨b,i⟩,he,hinv⟩
    have hb := hf b
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · have h₁ : l (b,1) = 0 := hinv.2 rfl
      have h₀ := hinv.1
      omega
    · have h₁ := hinv.1
      omega
  · intro h b
    have h₀ := hl (b,0)
    have h₁ := hl (b,1)
    have g₀ := hg (b,0)
    have g₁ := hg (b,1)
    constructor
    · by_contra! he
      exact h ⟨(b,1),by omega,by omega,fun h => absurd h (show (1 : Fin 2) ≠ 0 by decide)⟩
    · by_contra! he
      exact h ⟨(b,0),by omega,by omega,fun _ => (show l (b,1) = 0 by omega)⟩

end HookLean.Young.Loss
