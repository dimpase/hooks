import HookMathlib.RestrictionCrop
import HookMathlib.RestrictionMargins
import HookMathlib.RestrictionStrip

/-!
# First-column decomposition of a signed matrix

At a chosen active column the entries prescribe how far an intermediate
diagram extends the inner diagram. The other columns form a smaller
matrix. The allowed first columns are exactly the Pieri strips that fit
inside the outer diagram.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

variable {r m : ℕ} {D : YoungDiagram} {α : m.Partition}
  {J : Type} [Fintype J] [DecidableEq J] {t : J → Bool} {v : J → ℕ}
  {U : Finset J} {k : J}

abbrev StripTable (r : ℕ) (D A : YoungDiagram) (t : J → Bool) (v : J → ℕ) (U : Finset J) :=
  Table (@Prod.fst Bool (Fin r)) t (removed D A) v U

abbrev PieriStep (D : YoungDiagram) (α : m.Partition) (b : Bool) (q : ℕ) :=
  {γ : (m+q).Partition // Strip b (ofPartition γ) (ofPartition α) ∧ ofPartition γ ≤ D}

namespace StripTable

private def setColumn (M : Side r × J → ℕ) (k : J) (d : Side r → ℕ) (c : Side r × J) :=
  if c.2 = k then d c.1 else M c

private theorem setColumn_row (M : Side r × J → ℕ) (k : J) (d : Side r → ℕ) (p : Side r) :
    rowSum (setColumn M k d) p + M (p,k) = rowSum M p + d p := by
  rw [rowSum, rowSum, ← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ (fun i => M (p,i))
    (mem_univ k)]
  have he : ∑ i ∈ univ.erase k, setColumn M k d (p,i) = ∑ i ∈ univ.erase k, M (p,i) :=
    sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [he, setColumn, ite_eq_left rfl]
  dsimp only
  omega

private def join (h : Within r D (ofPartition α)) (t : J → Bool) (v : J → ℕ) (hk : k ∉ U) :
    (Σ γ : PieriStep D α (t k) (v k), StripTable r D (ofPartition γ.val) t v U) →
      StripTable r D (ofPartition α) t v (insert k U) := fun ⟨γ,M⟩ => by
  let d : Side r → ℕ := removed (ofPartition γ.val) (ofPartition α)
  have hγ := h.middle γ.property.1.le γ.property.2
  have hc : ∑ p, d p = v k := by
    have he := card_add_removed hγ.inner_rank h.inner_rank γ.property.1.le
    rw [card_ofPartition, card_ofPartition] at he
    exact Nat.add_left_cancel he
  refine ⟨setColumn M.val k d, fun p => ?_, fun i hi => ?_, fun p i hi => ?_, fun p i hpi => ?_⟩
  · have he := setColumn_row M.val k d p
    rw [M.property.rows, M.property.off _ _ hk, add_zero] at he
    exact he.trans (removed_add γ.property.1.le γ.property.2 p)
  · rcases mem_insert.mp hi with rfl | hi
    · simpa [colSum, setColumn] using hc
    · have hne : i ≠ k := ne_of_mem_of_not_mem hi hk
      simpa [colSum, setColumn, hne] using M.property.cols i hi
  · have hne : i ≠ k := fun e => hi (mem_insert.mpr (.inl e))
    exact (ite_eq_right hne).trans (M.property.off p i (fun hi' => hi (mem_insert_of_mem hi')))
  · by_cases hi : i = k
    · subst i
      rw [setColumn, ite_eq_left rfl]
      exact (h.strip_iff γ.property.1.le γ.property.2 _).mp γ.property.1 p hpi
    · exact (ite_eq_right hi).trans_le (M.property.cap p i hpi)

private theorem join_injective (h : Within r D (ofPartition α))
    (t : J → Bool) (v : J → ℕ) (hk : k ∉ U) : Function.Injective (join h t v hk) := by
  rintro ⟨⟨γ,hγ⟩,M⟩ ⟨⟨η,hη⟩,N⟩ he
  have he' : setColumn M.val k (removed (ofPartition γ) (ofPartition α)) =
      setColumn N.val k (removed (ofPartition η) (ofPartition α)) :=
    congrArg (fun X : StripTable r D (ofPartition α) t v (insert k U) => X.val) he
  have heq : γ = η := by
    apply ofPartition_injective
    refine eq_of_line_eq (h.middle hγ.1.le hγ.2).inner_rank (h.middle hη.1.le hη.2).inner_rank
      fun p => ?_
    have hp := congrFun he' (p,k)
    simp only [setColumn, ↓reduceIte, removed] at hp
    have h₁ := line_mono hγ.1.le p
    have h₂ := line_mono hη.1.le p
    omega
  subst η
  have hMN : M = N := by
    ext ⟨p,i⟩
    by_cases hi : i = k
    · subst i
      rw [M.property.off _ _ hk, N.property.off _ _ hk]
    · simpa [setColumn, hi] using congrFun he' (p,i)
  subst N
  rfl

private theorem join_surjective (h : Within r D (ofPartition α))
    (t : J → Bool) (v : J → ℕ) (hk : k ∉ U) : Function.Surjective (join h t v hk) := by
  intro M
  let l (p : Side r) := removed D (ofPartition α) p - M.val (p,k)
  have hl₀ (p : Side r) : l p ≤ removed D (ofPartition α) p := Nat.sub_le _ _
  have hl (p : Side r) : l p ≤ gap D p := (hl₀ p).trans (h.small p)
  let C := cut D l hl
  have hac : ofPartition α ≤ C := h.le_cut hl hl₀
  have hcd : C ≤ D := cut_le hl
  have hci := h.middle hac hcd
  have hc (p : Side r) : removed C (ofPartition α) p = M.val (p,k) := by
    have hp := removed_add hac hcd p
    rw [show removed D C p = l p from removed_cut h.rank hl p] at hp
    have := M.property.le_row p k
    unfold l at hp
    omega
  have hcard : C.card = m + v k := by
    have he := card_add_removed hci.inner_rank h.inner_rank hac
    simp only [card_ofPartition, hc] at he
    rw [← M.property.cols k (mem_insert_self _ _)]
    exact he.symm
  let γ := C.toPartition hcard
  have hγ : ofPartition γ = C := ofPartition_toPartition hcard
  have hstep : Strip (t k) (ofPartition γ) (ofPartition α) ∧ ofPartition γ ≤ D := by
    rw [hγ]
    refine ⟨(h.strip_iff hac hcd _).mpr fun p hp => ?_, hcd⟩
    rw [hc]
    exact M.property.cap p k hp
  have hN : IsTable (@Prod.fst Bool (Fin r)) t (removed D (ofPartition γ)) v U
      (setColumn M.val k 0) := by
    rw [hγ]
    refine ⟨fun p => ?_, fun i hi => ?_, fun p i hi => ?_, fun p i hpi => ?_⟩
    · have he := setColumn_row M.val k 0 p
      rw [M.property.rows, Pi.zero_apply, add_zero] at he
      rw [show removed D C p = l p from removed_cut h.rank hl p]
      unfold l
      omega
    · have hne : i ≠ k := ne_of_mem_of_not_mem hi hk
      simpa [colSum, setColumn, hne] using M.property.cols i (mem_insert_of_mem hi)
    · by_cases hne : i = k
      · simp [setColumn, hne]
      · exact (ite_eq_right hne).trans (M.property.off p i (by simp [hi,hne]))
    · by_cases hne : i = k
      · simp [setColumn, hne]
      · exact (ite_eq_right hne).trans_le (M.property.cap p i hpi)
  refine ⟨⟨⟨γ,hstep⟩,⟨_,hN⟩⟩, ?_⟩
  ext ⟨p,i⟩
  change setColumn (setColumn M.val k 0) k (removed (ofPartition γ) (ofPartition α)) (p,i) = _
  rw [hγ]
  by_cases hi : i = k <;> simp [setColumn, hi, hc]

/-- Adding the chosen column is a bijection between a choice of an intermediate
strip and a matrix for the remaining skew shape, and the original matrices. -/
def joinEquiv (h : Within r D (ofPartition α)) (t : J → Bool) (v : J → ℕ) (hk : k ∉ U) :
    (Σ γ : PieriStep D α (t k) (v k), StripTable r D (ofPartition γ.val) t v U) ≃
      StripTable r D (ofPartition α) t v (insert k U) :=
  Equiv.ofBijective (join h t v hk) ⟨join_injective h t v hk, join_surjective h t v hk⟩

end StripTable
end HookLean.Young
