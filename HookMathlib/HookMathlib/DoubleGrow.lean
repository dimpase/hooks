import HookMathlib.Quartic
import HookMathlib.DoubleLossTranspose

/-!
# Increasing any of the four gaps independently

Adding the two rows (x+y,y) changes row gaps by x and y and leaves
column gaps alone. Repeating on the other side lets us isolate
one short gap for the loss calculation. If the input has rank one,
we first create a second row of length two.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram HookLean.Semigroup

variable {n a m : ℕ} {μ : n.Partition}

private def pair (x y : ℕ) (i : Fin 2) := (if i = 0 then x else 0) + y

private theorem pair_anti (x y : ℕ) : Antitone (pair x y) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [pair]

def rowShift (x y : ℕ) : Nat.Partition (x+2*y) :=
  (ofRowLensFin (pair x y) (pair_anti x y)).toPartition (by
    rw [card_ofRowLensFin,Fin.sum_univ_two]
    simp [pair]
    omega)

theorem rowShift_zero (x y : ℕ) : (ofPartition (rowShift x y)).rowLen 0 = x+y := by
  rw [rowShift,ofPartition_toPartition]
  exact rowLen_ofRowLensFin _ _ 0

theorem rowShift_one (x y : ℕ) : (ofPartition (rowShift x y)).rowLen 1 = y := by
  rw [rowShift,ofPartition_toPartition]
  simpa [pair] using rowLen_ofRowLensFin (pair x y) (pair_anti x y) 1

theorem rowShift_two (x y : ℕ) : (ofPartition (rowShift x y)).rowLen 2 = 0 := by
  rw [rowShift,ofPartition_toPartition, rowLen_ofRowLensFin_eq_zero_of_le _ _ le_rfl]

theorem rank_rowShift (h : rank μ ≤ 2) (x y : ℕ) (hy : 2 ≤ (ofPartition μ).rowLen 1 + y) :
    rank (plus μ (rowShift x y)) = 2 := by
  refine rank_plus_eq h (rowShift_two x y) fun i => ?_
  have hl := (ofPartition μ).rowLen_anti 0 1 (by decide)
  fin_cases i
  · change 2 ≤ (ofPartition μ).rowLen 0 + (ofPartition (rowShift x y)).rowLen 0
    rw [rowShift_zero]
    omega
  · change 2 ≤ (ofPartition μ).rowLen 1 + (ofPartition (rowShift x y)).rowLen 1
    rwa [rowShift_one]

theorem rank_shift (h : rank μ = 2) (x y : ℕ) : rank (plus μ (rowShift x y)) = 2 :=
  rank_rowShift h.le x y (le_add_right (rank_le_line h (false,1)))

theorem rowShift_gap (h : rank μ = 2) (x y : ℕ) (i : Fin 2) :
    gapList (plus μ (rowShift x y)) (false,i) = gapList μ (false,i) + if i = 0 then x else y := by
  have hr := rank_shift h x y
  have he : 2 ≤ (ofPartition μ).rowLen 1 := rank_le_line h (false,1)
  have hl := (ofPartition μ).rowLen_anti 0 1 (by decide)
  unfold gapList
  rcases show i = 0 ∨ i = 1 from by omega with rfl | rfl
  · rw [Loss.first_gap hr, Loss.first_gap h]
    change (ofPartition (plus μ (rowShift x y))).rowLen 0 -
      (ofPartition (plus μ (rowShift x y))).rowLen 1 =
        (ofPartition μ).rowLen 0 - (ofPartition μ).rowLen 1 + x
    rw [adds_plus, adds_plus, rowShift_zero, rowShift_one]
    omega
  · rw [Loss.second_gap hr, Loss.second_gap h]
    change (ofPartition (plus μ (rowShift x y))).rowLen 1 - 2 =
      (ofPartition μ).rowLen 1 - 2 + y
    rw [adds_plus, rowShift_one]
    omega

theorem rowShift_col (h : rank μ = 2) (x y : ℕ) (i : Fin 2) :
    gapList (plus μ (rowShift x y)) (true,i) = gapList μ (true,i) := by
  have hr : rank μ.conjugate = 2 := by rwa [rank_conjugate]
  have he : rank (addCols μ.conjugate (rowShift x y)) = 2 := by
    rw [addCols, Nat.Partition.conjugate_conjugate, rank_conjugate, rank_shift h]
  have hh := row_gap_eq hr (rowShift_two x y) he i
  rw [addCols, Nat.Partition.conjugate_conjugate, Loss.gap_turn, Loss.gap_turn] at hh
  exact hh

/-- One enlargement of a rank-two square by an arbitrary vector of gaps. -/
theorem increase_gaps (h : rank μ = 2) (ha : a < n) (g : Side 2 → ℕ) :
    ∃ N, ∃ hN : a < N, ∃ ν : N.Partition, rank ν = 2 ∧
      (∀ p, gapList ν p = gapList μ p + g p) ∧
      kronecker μ μ (hookPartition n a ha) ≤ kronecker ν ν (hookPartition N a hN) := by
  let τ := rowShift (g (false,0)) (g (false,1))
  let ρ := rowShift (g (true,0)) (g (true,1))
  let σ := plus μ τ
  have hs : rank σ = 2 := rank_shift h _ _
  have ht : rank σ.conjugate = 2 := by rwa [rank_conjugate]
  have he : rank (addCols σ ρ) = 2 := by
    rw [addCols, rank_conjugate]
    exact rank_shift ht _ _
  refine ⟨_,Nat.lt_of_lt_of_le ha ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    addCols σ ρ,he,?_, (lengthen_rows μ μ ha τ).trans (lengthen_cols σ σ _ ρ)⟩
  rintro ⟨b,i⟩
  cases b
  · unfold gapList
    rw [row_gap_eq hs (rowShift_two ..) he]
    have hg := rowShift_gap h (g (false,0)) (g (false,1)) i
    fin_cases i <;> exact hg
  · unfold gapList
    rw [addCols, Loss.gap_turn]
    change gapList (plus σ.conjugate ρ) (false,i) = gapList μ (true,i) + _
    rw [rowShift_gap ht]
    have hs' : gapList σ.conjugate (false,i) = gapList μ (true,i) :=
      (Loss.gap_turn σ _).trans (rowShift_col h _ _ i)
    rw [hs']
    fin_cases i <;> rfl

/-- If the square is missing, fill the second row up to length two.
The new terminal row gap is zero. -/
private theorem seed_short (h : rank μ ≤ 2) (ha : a < n)
    (hs : ¬ Separated 2 (m+1) μ) :
    ∃ N, ∃ hN : a < N, ∃ ν : N.Partition, rank ν = 2 ∧ (∃ p, gapList ν p ≤ m) ∧
      kronecker μ μ (hookPartition n a ha) ≤ kronecker ν ν (hookPartition N a hN) := by
  by_cases he : rank μ = 2
  · refine ⟨n,ha,μ,he,?_,le_rfl⟩
    by_contra! hh
    exact hs ⟨he,hh⟩
  · let y := 2 - (ofPartition μ).rowLen 1
    have hl := (rank_le_iff μ (r := 1)).mp (by omega)
    have hy : (ofPartition μ).rowLen 1 + y = 2 := by unfold y; omega
    have hr := rank_rowShift h 0 y hy.ge
    refine ⟨_,Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _),_,hr,⟨(false,1),?_⟩,
      lengthen_rows μ μ ha (rowShift 0 y)⟩
    rw [gapList, Loss.second_gap hr]
    change (ofPartition (plus μ (rowShift 0 y))).rowLen 1 - 2 ≤ m
    rw [adds_plus, rowShift_one,hy]
    omega

theorem isolate_short_gap (h : rank μ ≤ 2) (ha : a < n)
    (hs : ¬ Separated 2 (m+1) μ) :
    ∃ N, ∃ hN : a < N, ∃ ν : N.Partition, rank ν = 2 ∧
      (∃ p : Side 2, gap (ofPartition ν) p = m ∧
        ∀ q : Side 2, q ≠ p → 2*m+2 ≤ gap (ofPartition ν) q) ∧
      kronecker μ μ (hookPartition n a ha) ≤ kronecker ν ν (hookPartition N a hN) := by
  obtain ⟨t,ht,σ,hr,⟨p,hp⟩,hl⟩ := seed_short h ha hs
  let g := fun q => if q = p then m - gapList σ p else 2*m+2
  obtain ⟨N,hN,ν,hν,hg,hu⟩ := increase_gaps hr ht g
  refine ⟨N,hN,ν,hν,⟨p,?_,?_⟩,hl.trans hu⟩
  · exact (hg p).trans (by simp [g,hp])
  · intro q hq
    change _ ≤ gapList ν q
    rw [hg,show g q = 2*m+2 by simp [g,hq]]
    exact Nat.le_add_left _ _

end HookLean.Young
