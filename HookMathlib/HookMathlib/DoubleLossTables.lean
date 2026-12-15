import HookMathlib.DoubleLossGeometry
import HookMathlib.RestrictionFlowBridge

/-!
# Counting the matrices with valid margins

The common margins recover the inner rank-two diagram even if two
segments overlap. The full-flow count splits into a sum of matrix counts
over intact diagrams and the invalid-margin stars.
-/

noncomputable section
namespace HookLean.Young.Loss
open YoungDiagram

variable {n m j : ℕ} {μ : n.Partition}

abbrev Active (m j : ℕ) (μ : n.Partition) :=
  {α : (n-j).Partition // Intact m (ofPartition μ) (ofPartition α)}

def Excluded (m : ℕ) (μ : n.Partition) (F : FullFlow 2 j 0) : Prop :=
  ∃ p : Side 2, gap (ofPartition μ) p = m ∧ Invalid m p (rowSum F.val)

abbrev Dropped (m j : ℕ) (μ : n.Partition) :=
  {F : FullFlow 2 j 0 // Excluded m μ F}

abbrev Kept (m j : ℕ) (μ : n.Partition) :=
  {F : FullFlow 2 j 0 // ¬Excluded m μ F}

abbrev WithTable (m j : ℕ) (μ : n.Partition) :=
  Σ α : Active m j μ, CommonTable 2 μ μ α.val

private theorem capped_iff (p q : Side 2) : p.1 ≠ (!q.1) ↔ p.1 = q.1 := by
  cases hp : p.1 <;> cases hq : q.1 <;> decide

private def keep (hj : j < n) (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p) :
    WithTable m j μ → Kept m j μ := fun ⟨α,T⟩ => by
  have h := α.property
  have hflow : IsFlow j 0 T.val := by
    refine ⟨?_,fun p => ?_,fun p q he => T.property.cap p q ((capped_iff _ _).mpr he)⟩
    · have he := card_add_removed h.outer h.inner h.le
      rw [card_ofPartition, card_ofPartition] at he
      simp only [T.property.rows]
      omega
    · rw [T.property.rows, T.property.cols p (Finset.mem_univ _), sub_self, Pi.zero_apply]
  refine ⟨⟨T.val,hflow⟩, ?_⟩
  change ¬ ∃ p, gap (ofPartition μ) p = m ∧ Invalid m p (rowSum T.val)
  rw [funext T.property.rows]
  exact (fits_iff hg h.small).mp h.fits

private theorem keep_injective (hj : j < n) (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p) :
    Function.Injective (keep hj hg) := by
  rintro ⟨⟨α,hα⟩,M⟩ ⟨⟨β,hβ⟩,N⟩ he
  have he' : M.val = N.val := congrArg (fun F : Kept m j μ => F.val.val) he
  have hab : α = β := by
    apply ofPartition_injective
    refine eq_of_line_eq hα.inner hβ.inner fun p => ?_
    have hh := congrArg (fun T => rowSum T p) he'
    rw [M.property.rows, N.property.rows] at hh
    have ha := line_mono hα.le p
    have hb := line_mono hβ.le p
    simp only [removed] at hh
    omega
  subst β
  have hmn : M = N := Subtype.ext he'
  subst N
  rfl

private theorem keep_surjective (hj : j < n) (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p)
    (hr : rank μ = 2) (hm : (j+1)/2 ≤ m+1) : Function.Surjective (keep hj hg) := by
  rintro ⟨F,hF⟩
  have hs (p : Side 2) : rowSum F.val p ≤ m+1 := (F.property.half p).1.trans hm
  have hf : Fits (ofPartition μ) (rowSum F.val) := (fits_iff hg hs).mpr hF
  obtain ⟨A,hA,he⟩ := hf.exists_inner hr hs
  have hc : A.card = n-j := by
    have ht := card_add_removed hA.outer hA.inner hA.le
    simp only [he, F.property.total, card_ofPartition] at ht
    omega
  let α := A.toPartition hc
  have hα : ofPartition α = A := ofPartition_toPartition hc
  have ha : Intact m (ofPartition μ) (ofPartition α) := by rwa [hα]
  have ht : IsTable (@Prod.fst Bool (Fin 2)) (fun p : Side 2 => !p.1)
      (removed (ofPartition μ) (ofPartition α)) (removed (ofPartition μ) (ofPartition α))
      Finset.univ F.val := by
    rw [hα]
    refine ⟨fun p => (he p).symm, fun p _ => ?_, fun _ i h => (h (Finset.mem_univ i)).elim,
      fun p q hpq => F.property.cap p q ((capped_iff _ _).mp hpq)⟩
    rw [he]
    have hd := F.property.div p
    rw [Pi.zero_apply] at hd
    omega
  exact ⟨⟨⟨α,ha⟩,⟨F.val,ht⟩⟩,rfl⟩

def keptEquiv (hj : j < n) (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p)
    (hr : rank μ = 2) (hm : (j+1)/2 ≤ m+1) : WithTable m j μ ≃ Kept m j μ :=
  Equiv.ofBijective (keep hj hg) ⟨keep_injective hj hg, keep_surjective hj hg hr hm⟩

open scoped Classical in
theorem full_split (hj : j < n) (hg : ∀ p : Side 2, m ≤ gap (ofPartition μ) p)
    (hr : rank μ = 2) (hm : (j+1)/2 ≤ m+1) :
    Nat.card (FullFlow 2 j 0) = Nat.card (Dropped m j μ) +
      ∑ α : Active m j μ, Nat.card (CommonTable 2 μ μ α.val) := by
  rw [← Nat.card_congr (Equiv.sumCompl (α := FullFlow 2 j 0) (Excluded m μ)), Nat.card_sum,
    ← Nat.card_congr (keptEquiv hj hg hr hm), Nat.card_sigma]

theorem dropped_one {p : Side 2} (he : gap (ofPartition μ) p = m)
    (hlarge : ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition μ) q) (j : ℕ) :
    Nat.card (Dropped m j μ) = Nat.card (Bad m j p) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun F => ⟨?_, fun h => ⟨p,he,h⟩⟩
  rintro ⟨q,hq,h⟩
  have hp : q = p := by_contra fun hne => by have := hlarge q hne; omega
  exact hp ▸ h

theorem dropped_all (hg : ∀ p : Side 2, gap (ofPartition μ) p = m) (j : ℕ) :
    Nat.card (Dropped m j μ) = Nat.card (BadAny m j) := by
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun F => ?_
  simp [Excluded, hg]

end HookLean.Young.Loss
