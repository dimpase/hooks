import HookMathlib.DoubleShape
import HookMathlib.DoubleStrict
import HookMathlib.RestrictionFlows

/-!
# The equality construction in rank two

These statements use the actual lists of positive rows, so the four
gap inequalities and the extremizing examples agree directly with
the notation (A,B,2^C,1^D) in the paper.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {n s a A B C D : ℕ}

theorem rowLens_inj {X Y : YoungDiagram} (h : X.rowLens = Y.rowLens) : X = Y :=
  equivListRowLens.injective (Subtype.ext h)

def doubleGaps (A B C D : ℕ) (p : Side 2) : ℕ :=
  if p.1 then (if p.2 = 0 then D else C) else (if p.2 = 0 then A-B else B-2)

theorem double_rows (h₁ : B ≤ A) (h₂ : 2 ≤ B) (C D : ℕ) :
    (doubleEnds (doubleGaps A B C D)).diagram.rowLens = Extremal.double A B C D := by
  rw [doubleEnds_rows]
  simp [doubleGaps, Nat.sub_add_cancel h₂, show A-B+(B-2)+2 = A by omega]

theorem gap_condition (A B C D s : ℕ) :
    (∀ p : Side 2, s ≤ doubleGaps A B C D p) ↔ ∀ x ∈ Extremal.gaps A B C D, s ≤ x := by
  simp only [Extremal.gaps, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro h _ (rfl|rfl|rfl|rfl)
    · exact h (false,0)
    · exact h (false,1)
    · exact h (true,1)
    · exact h (true,0)
  · rintro h ⟨b,i⟩
    apply h
    cases b <;> fin_cases i <;> simp [doubleGaps]

theorem separated_iff_double (μ : n.Partition) (s : ℕ) :
    Separated 2 s μ ↔ ∃ A B C D, B ≤ A ∧ 2 ≤ B ∧
      (ofPartition μ).rowLens = Extremal.double A B C D ∧
      ∀ x ∈ Extremal.gaps A B C D, s ≤ x := by
  constructor
  · intro h
    let g := gapList μ
    refine ⟨g (false,0)+g (false,1)+2, g (false,1)+2, g (true,1), g (true,0),
      by omega, by omega, ?_, ?_⟩
    · exact (congrArg rowLens (doubleEnds_inverse h.rank)).symm.trans (doubleEnds_rows g)
    · have hl (p : Side 2) : s ≤ g p := h.gap p
      have := hl (false,0)
      have := hl (false,1)
      have := hl (true,0)
      have := hl (true,1)
      simp [Extremal.gaps]
      omega
  · rintro ⟨A,B,C,D,h₁,h₂,he,hg⟩
    have hd := rowLens_inj (he.trans (double_rows h₁ h₂ C D).symm)
    refine ⟨by rw [rank,hd,Ends.rank_diagram], fun p => ?_⟩
    rw [hd, doubleEnds_gap]
    exact (gap_condition ..).mpr hg p

theorem rank_two_iff (μ : n.Partition) :
    rank μ = 2 ↔ Extremal.RankTwo (ofPartition μ).rowLens := by
  have he : rank μ = 2 ↔ Separated 2 0 μ :=
    ⟨fun h => ⟨h,fun _ => Nat.zero_le _⟩, Separated.rank⟩
  rw [he, separated_iff_double]
  simp [Extremal.RankTwo]

/-- Every choice of four sufficiently large gaps attains the quartic. -/
theorem separated_quartic {μ : n.Partition} (ha : a < n) (hμ : Separated 2 ((a+1)/2) μ) :
    kronecker μ μ (hookPartition n a ha) = Extremal.Q a := by
  rw [hook_flow_self μ ha hμ, zero_flow_card]

theorem witness_exists {m t : ℕ} (hn : 6*m+4+t = n) :
    ∃ μ : n.Partition, (ofPartition μ).rowLens = Extremal.witness m t ∧ Separated 2 m μ := by
  let E := doubleEnds (doubleGaps (2*m+2+t) (m+2) m m)
  have he : E.diagram.rowLens = Extremal.witness m t := double_rows (by omega) (by omega) _ _
  have hc : E.size = n := by
    rw [← E.card, ← sum_rowLens_eq_card, he, Extremal.witness_size, hn]
  refine ⟨E.shape hc, by rw [Ends.of_shape, he], ?_⟩
  apply (separated_iff_double _ _).mpr
  refine ⟨_,_,m,m, show m+2 ≤ 2*m+2+t by omega, by omega, ?_, ?_⟩
  · rw [Ends.of_shape]
    exact he
  · rw [Extremal.witness_gaps]
    simp

end HookLean.Young
