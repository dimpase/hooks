import HookMathlib.RestrictionSkew
import HookMathlib.RestrictionHalf

/-!
# From pairs of removals to flows

A matrix with the prescribed divergence leaves the very same inner
diagram on its two sides: the differences of the margins are exactly
the differences of the extension lengths. This gives a bijection with
all terms in the skew Schur sum for the two consecutive hooks.
-/

noncomputable section
namespace HookLean.Young
open TauCeti YoungDiagram Finset

variable {r m n j : ℕ} {μ ν : n.Partition}

def Common (r : ℕ) (μ ν : n.Partition) (α : m.Partition) :=
  Within r (ofPartition μ) (ofPartition α) ∧ Within r (ofPartition ν) (ofPartition α)

abbrev CommonTable (r : ℕ) (μ ν : n.Partition) (α : m.Partition) :=
  Table (@Prod.fst Bool (Fin r)) (fun p : Side r => !p.1)
    (removed (ofPartition μ) (ofPartition α)) (removed (ofPartition ν) (ofPartition α)) univ

private theorem cap_iff (b c : Bool) : b ≠ (!c) ↔ b = c := by
  cases b <;> cases c <;> decide

/-- The column and row removals stay within the corresponding gaps. -/
def SmallMargins (r j : ℕ) (μ ν : n.Partition) : Prop :=
  ∀ M : FullFlow r j (delta r μ ν), ∀ p,
    rowSum M.val p ≤ gap (ofPartition μ) p ∧ colSum M.val p ≤ gap (ofPartition ν) p

namespace CommonTable

private def assemble (r j : ℕ) (μ ν : n.Partition) (hj : j < n) :
    (Σ α : {α : (n-j).Partition // Common r μ ν α}, CommonTable r μ ν α.val) →
      FullFlow r j (delta r μ ν) := fun ⟨α,M⟩ => by
  have hμ := α.property.1
  have hν := α.property.2
  refine ⟨M.val, ?_, fun p => ?_, fun p q he => ?_⟩
  · simp only [M.property.rows, hμ.sum]
    omega
  · rw [M.property.rows, M.property.cols p (mem_univ p)]
    have ha := hμ.inner_line p
    have hm := line_mono hμ.le p
    have hn := line_mono hν.le p
    unfold removed delta extension
    omega
  · exact M.property.cap p q ((cap_iff _ _).mpr he)

private theorem assemble_injective (r j : ℕ) (μ ν : n.Partition) (hj : j < n) :
    Function.Injective (assemble r j μ ν hj) := by
  rintro ⟨⟨α,hα⟩,M⟩ ⟨⟨β,hβ⟩,N⟩ he
  have he' : M.val = N.val := congrArg (fun F : FullFlow r j (delta r μ ν) => F.val) he
  have hab : α = β := by
    apply ofPartition_injective
    refine eq_of_line_eq hα.1.inner_rank hβ.1.inner_rank fun p => ?_
    have hrow := congrArg (fun F => rowSum F p) he'
    rw [M.property.rows, N.property.rows] at hrow
    have := line_mono hα.1.le p
    have := line_mono hβ.1.le p
    unfold removed at hrow
    dsimp only at hrow
    omega
  subst β
  have hmn : M = N := Subtype.ext he'
  subst N
  rfl

private theorem assemble_surjective (hμ : rank μ = r) (hν : rank ν = r)
    (hj : j < n) (hs : SmallMargins r j μ ν) : Function.Surjective (assemble r j μ ν hj) := by
  intro F
  have hr p := (hs F p).1
  have hc p := (hs F p).2
  let A := cut (ofPartition μ) (rowSum F.val) hr
  let B := cut (ofPartition ν) (colSum F.val) hc
  have hm : Within r (ofPartition μ) A := within_cut hμ hr
  have hn : Within r (ofPartition ν) B := within_cut hν hc
  have heq : A = B := by
    refine eq_of_line_eq hm.inner_rank hn.inner_rank fun p => ?_
    have hd := F.property.div p
    have h₁ := rank_le_line hμ p
    have h₂ := rank_le_line hν p
    unfold delta extension at hd
    unfold A B
    rw [line_cut hμ, line_cut hν]
    omega
  have ha : A.card = n-j := by
    have he : A.card + ∑ p, rowSum F.val p = (ofPartition μ).card := card_cut hμ hr
    rw [card_ofPartition, F.property.total] at he
    omega
  let α := A.toPartition ha
  have hα : ofPartition α = A := ofPartition_toPartition ha
  have hcom : Common r μ ν α := by
    unfold Common
    rw [hα]
    exact ⟨hm, heq.symm ▸ hn⟩
  refine ⟨⟨⟨α,hcom⟩,⟨F.val, fun p => ?_, fun p _ => ?_, fun _ q h => (h (mem_univ q)).elim,
    fun p q hpq => F.property.cap p q ((cap_iff _ _).mp hpq)⟩⟩, rfl⟩
  · change _ = removed (ofPartition μ) (ofPartition α) p
    rw [hα]
    exact (removed_cut hμ hr p).symm
  · change _ = removed (ofPartition ν) (ofPartition α) p
    rw [hα, heq]
    exact (removed_cut hν hc p).symm

def flowEquiv (hμ : rank μ = r) (hν : rank ν = r) (hj : j < n) (hs : SmallMargins r j μ ν) :
    (Σ α : {α : (n-j).Partition // Common r μ ν α}, CommonTable r μ ν α.val) ≃
      FullFlow r j (delta r μ ν) :=
  Equiv.ofBijective (assemble r j μ ν hj)
    ⟨assemble_injective _ _ _ _ hj, assemble_surjective hμ hν hj hs⟩

end CommonTable

private theorem hookPair_full_aux (hμ : rank μ = r) (hν : rank ν = r) (hj : j < n)
    (hs : SmallMargins r j μ ν)
    (hc : ∀ α : (n-j).Partition, ofPartition α ≤ ofPartition μ → ofPartition α ≤ ofPartition ν →
      stableHallInner ℂ j (skewSchur j μ α) (skewSchur j ν.conjugate α.conjugate) ≠ 0 →
      Common r μ ν α) :
    hookPair μ ν j = Nat.card (FullFlow r j (delta r μ ν)) := by
  classical
  apply Int.cast_injective (α := ℂ)
  rw [hookPair_skew μ ν hj, Int.cast_natCast,
    ← Nat.card_congr (CommonTable.flowEquiv hμ hν hj hs), Nat.card_sigma, Nat.cast_sum]
  let f (α : (n-j).Partition) :=
    stableHallInner ℂ j (skewSchur j μ α) (skewSchur j ν.conjugate α.conjugate)
  refine Eq.trans (b := ∑ α : (n-j).Partition with Common r μ ν α, f α) ?_ ?_
  · rw [sum_filter, sum_filter]
    refine sum_congr rfl fun α _ => ?_
    by_cases h : Common r μ ν α
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.le, h.2.le⟩]
    · rw [ite_eq_right h]
      split
      · rename_i he
        exact by_contra fun hn => h (hc α he.1 he.2 hn)
      · rfl
  · rw [sum_subtype _ (p := Common r μ ν) (by simp) f]
    refine sum_congr rfl fun α _ => ?_
    exact skew_pair_table α.property.1 α.property.2 (by omega)

/-- The two-hook sum counts the full flows, with all `2r` diagonals present. -/
theorem hookPair_full (μ ν : n.Partition) (hj : j < n)
    (hμ : Separated r j μ) (hν : Separated r j ν) :
    hookPair μ ν j = Nat.card (FullFlow r j (delta r μ ν)) := by
  refine hookPair_full_aux hμ.rank hν.rank hj ?_ ?_
  · exact fun F p => ⟨(F.property.row_le p).trans (hμ.gap p),
      (F.property.col_le p).trans (hν.gap p)⟩
  · exact fun _ hm hn _ => ⟨hμ.within (by omega) hm, hν.within (by omega) hn⟩

/-- For equal diagrams half-gaps suffice on both sides of the bijection. -/
theorem hookPair_full_self (μ : n.Partition) (hj : j < n) (hμ : Separated r ((j+1)/2) μ) :
    hookPair μ μ j = Nat.card (FullFlow r j 0) := by
  rw [← delta_self r μ]
  refine hookPair_full_aux hμ.rank hμ.rank hj ?_ ?_
  · intro F p
    obtain ⟨F,hf⟩ := F
    rw [delta_self] at hf
    exact ⟨(hf.half p).1.trans (hμ.gap p), (hf.half p).2.trans (hμ.gap p)⟩
  · intro α hm _ h
    have hw := skew_within_self (by omega) hμ hm h
    exact ⟨hw,hw⟩

end HookLean.Young
