import HookMathlib.RowDPSteps

/-!
# The order of row pairs and their running-total tests

Each row is traversed in column order. The sign row comes first in
each pair. Its test imposes the bound on that row, and the other test
imposes the prescribed sum of the pair.
-/

namespace HookLean.RowDP

open Hooks
open Young (interleave)
variable {d e n : ℕ}

def rowCells (e : ℕ) (i : Fin (2*d)) : List (Cell d e) :=
  (List.finRange (2*e)).map (fun j => (i,j))

theorem mem_rowCells (p : Cell d e) (i : Fin (2*d)) :
    p ∈ rowCells e i ↔ p.1 = i := by
  rcases p with ⟨k,j⟩
  simp [rowCells, Prod.ext_iff, eq_comm]

def visit (i : Fin (2*d)) (f : ℕ → Bool) (ops : List (Op d e)) : List (Op d e) :=
  (rowCells e i).map Op.cell ++ .test f :: ops

private theorem pending_visit (i : Fin (2*d)) (f : ℕ → Bool) (ops : List (Op d e)) :
    pending (visit i f ops) = rowCells e i ++ pending ops := by
  rw [visit]
  induction rowCells e i <;> simp [pending, *]

private theorem passes_visit (i : Fin (2*d)) (f : ℕ → Bool) (ops : List (Op d e))
    (M : BoundedTable d e n) :
    passes (visit i f ops) M ↔ f (total (entries (mask (pending ops) M))) ∧ passes ops M := by
  rw [visit]
  induction rowCells e i <;> simp [passes, *]

/-- Pair traversal beginning after rows of prescribed total `L`. -/
def pairs (e : ℕ) (u : Coordinates d) (σ : Perm d) : ℕ → List (Fin d) → List (Op d e)
  | _, [] => []
  | L, i :: is =>
    visit (interleave d (i,true)) (fun C => decide (L ≤ C ∧ C ≤ L + u.leg (σ i)))
      (visit (interleave d (i,false)) (fun C => decide (C = L + pairSize u σ i))
        (pairs e u σ (L + pairSize u σ i) is))

def schedule (e : ℕ) (u : Coordinates d) (σ : Perm d) : List (Op d e) :=
  pairs e u σ 0 (List.finRange d)

private theorem pending_pairs (u : Coordinates d) (σ : Perm d) (L : ℕ) (is : List (Fin d))
    (i : Fin d) (b : Bool) (j : Fin (2*e)) :
    (interleave d (i,b),j) ∈ pending (pairs e u σ L is) ↔ i ∈ is := by
  induction is generalizing L with
  | nil => simp [pairs, pending]
  | cons k ks ih =>
    cases b <;> simp [pairs, pending_visit, mem_rowCells, ih]

theorem schedule_all (u : Coordinates d) (σ : Perm d) (p : Cell d e) :
    p ∈ pending (schedule e u σ) := by
  rcases p with ⟨k,j⟩
  obtain ⟨⟨i,b⟩, rfl⟩ := (interleave d).surjective k
  exact (pending_pairs _ _ _ _ i b j).mpr (List.mem_finRange _)

private theorem nodup_row (i : Fin (2*d)) (ps : List (Cell d e)) (hn : ps.Nodup)
    (hi : ∀ j, (i,j) ∉ ps) : (rowCells e i ++ ps).Nodup := by
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun _ _ h => congrArg Prod.snd h),
    hn, ?_⟩
  rintro ⟨k,j⟩ hk b hb rfl
  have h : k = i := (mem_rowCells _ _).mp hk
  exact hi j (h ▸ hb)

theorem schedule_nodup (e : ℕ) (u : Coordinates d) (σ : Perm d) :
    (pending (schedule e u σ)).Nodup := by
  suffices h : ∀ (is : List (Fin d)) (L : ℕ), is.Nodup → (pending (pairs e u σ L is)).Nodup from
    h _ _ (List.nodup_finRange d)
  intro is L hn
  induction is generalizing L with
  | nil => simp [pairs, pending]
  | cons i is ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    rw [pairs, pending_visit, pending_visit]
    refine nodup_row _ _ (nodup_row _ _ (ih _ hn) ?_) ?_
    · intro j
      simp [pending_pairs, hi]
    · intro j
      simp [mem_rowCells, pending_pairs, hi]

theorem schedule_cells (e : ℕ) (u : Coordinates d) (σ : Perm d) :
    (pending (schedule e u σ)).length = 4*d*e := by
  have h : (pending (schedule e u σ)).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun p => List.mem_toFinset.mpr (schedule_all _ _ p)
  rw [← List.toFinset_card_of_nodup (schedule_nodup e u σ), h, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

private theorem total_row (M : BoundedTable d e n) (i : Fin (2*d)) (ps : List (Cell d e))
    (hn : (rowCells e i ++ ps).Nodup) :
    total (entries (mask ps M)) =
      total (entries (mask (rowCells e i ++ ps) M)) + rows (entries M) i := by
  have hi : ∀ j, (i,j) ∉ ps := fun j h =>
    (List.nodup_append.mp hn).2.2 (i,j) ((mem_rowCells _ _).mpr rfl) _ h rfl
  rw [← total_rows, ← total_rows,
    ← Fintype.sum_ite_eq' i (rows (entries M)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k = i
  · subst k
    simp [rows, entries, mask, mem_rowCells, hi]
  · simp [rows, entries, mask, mem_rowCells, hk]

private theorem passes_pairs (u : Coordinates d) (σ : Perm d) (M : BoundedTable d e n)
    (L : ℕ) (is : List (Fin d)) (hn : (pending (pairs e u σ L is)).Nodup)
    (hL : total (entries (mask (pending (pairs e u σ L is)) M)) = L) :
    passes (pairs e u σ L is) M ↔ ∀ i ∈ is, PairOK u σ (rows (entries M)) i := by
  induction is generalizing L with
  | nil => simp [pairs, passes]
  | cons i is ih =>
    simp only [pairs, pending_visit] at hn hL
    have h1 := total_row M _ _ hn
    have h2 := total_row M _ _ hn.of_append_right
    rw [hL] at h1
    rw [h1] at h2
    simp only [pairs, passes_visit, pending_visit, decide_eq_true_eq, List.forall_mem_cons]
    have htest :
        total (entries (mask (pending (pairs e u σ (L + pairSize u σ i) is)) M)) =
          L + pairSize u σ i ↔
        rows (entries M) (interleave d (i,true)) + rows (entries M) (interleave d (i,false))
          = pairSize u σ i := by
      rw [h2, Nat.add_assoc]
      omega
    by_cases ht : total (entries (mask (pending (pairs e u σ (L + pairSize u σ i) is)) M)) =
        L + pairSize u σ i
    · rw [ih _ hn.of_append_right.of_append_right ht, h1]
      simp [PairOK, ht, htest.mp ht]
    · simp [PairOK, ht, mt htest.mpr ht]

/-- The running-total guards are equivalent to the row constraints. -/
theorem schedule_passes (u : Coordinates d) (σ : Perm d) (M : BoundedTable d e n) :
    passes (schedule e u σ) M ↔ Fits u σ (rows (entries M)) := by
  have h0 : total (entries (mask (pending (schedule e u σ)) M)) = 0 := by
    simp [total, mask, entries, schedule_all]
  simpa [schedule, Fits] using passes_pairs u σ M 0 (List.finRange d) (schedule_nodup e u σ) h0

end HookLean.RowDP
