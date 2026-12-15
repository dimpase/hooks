import HookMathlib.LossDefs
import HookMathlib.SquareData

/-!
# Relabeling a large margin

A symmetry puts the chosen line at the first row vertex and its mate
at the second row vertex. At odd degree, the large-margin classes for
the four different vertices are disjoint.
-/

namespace HookLean.Young.Loss

open Square (A B C D vertex_cases)
variable {m j : ℕ}

private def swapLabels (p q : Side 2) : Side 2 :=
  (if p.1 then !q.1 else q.1, if p.2 = 0 then q.2 else if q.2 = 0 then 1 else 0)

private theorem labels_inv (p : Side 2) : Function.Involutive (swapLabels p) := by
  intro q
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
    rcases vertex_cases q with rfl | rfl | rfl | rfl <;> rfl

private def labels (p : Side 2) : Equiv.Perm (Side 2) :=
  ⟨swapLabels p, swapLabels p, labels_inv p, labels_inv p⟩

private theorem label_A (p : Side 2) : labels p A = p := by
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;> rfl

private theorem label_C (p : Side 2) : labels p C = mate p := by
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;> rfl

private def move (p : Side 2) (M : Square.Matrix) : Square.Matrix :=
  fun q => M (labels p q.1, labels p q.2)

private theorem move_row (p : Side 2) (M : Square.Matrix) (i : Side 2) :
    rowSum (move p M) i = rowSum M (labels p i) :=
  Equiv.sum_comp (labels p) (fun q => M (labels p i,q))

private theorem move_col (p : Side 2) (M : Square.Matrix) (i : Side 2) :
    colSum (move p M) i = colSum M (labels p i) :=
  Equiv.sum_comp (labels p) (fun q => M (q,labels p i))

private def moveFlow (p : Side 2) (F : FullFlow 2 j 0) : FullFlow 2 j 0 := by
  refine ⟨move p F.val, ?_, ?_, ?_⟩
  · simp only [move_row, Equiv.sum_comp (labels p) (rowSum F.val), F.property.total]
  · intro i
    rw [move_row, move_col]
    exact F.property.div _
  · intro i k he
    apply F.property.cap (labels p i) (labels p k)
    change (swapLabels p i).1 = (swapLabels p k).1
    simp [swapLabels, he]

private theorem move_inv (p : Side 2) : Function.Involutive (moveFlow (j := j) p) := by
  intro F
  apply Subtype.ext
  funext q
  change F.val (swapLabels p (swapLabels p q.1), swapLabels p (swapLabels p q.2)) = F.val q
  rw [labels_inv p q.1, labels_inv p q.2]

/-- The high row is `A`. Its mate `C` must vanish when `i=0`. -/
abbrev High (m j : ℕ) (i : Fin 2) :=
  {F : FullFlow 2 j 0 // rowSum F.val A = m+1 ∧ (i = 0 → rowSum F.val C = 0)}

def badEquiv (m j : ℕ) (p : Side 2) : Bad m j p ≃ High m j p.2 := by
  let σ : Equiv.Perm (FullFlow 2 j 0) :=
    ⟨moveFlow p, moveFlow p, move_inv p, move_inv p⟩
  refine σ.subtypeEquiv fun F => ?_
  change Invalid m p (rowSum F.val) ↔
    rowSum (move p F.val) A = m+1 ∧ (p.2 = 0 → rowSum (move p F.val) C = 0)
  rw [move_row, move_row, label_A, label_C]
  rfl

theorem invalid_unique {F : FullFlow 2 (2*m+1) 0} {p q : Side 2}
    (hp : Invalid m p (rowSum F.val)) (hq : Invalid m q (rowSum F.val)) : p = q := by
  by_contra hpq
  have h := Finset.sum_le_sum_of_subset (f := rowSum F.val) (Finset.subset_univ {p,q})
  rw [Finset.sum_pair hpq, hp.1, hq.1, F.property.total] at h
  omega

private def forget (m j : ℕ) : (Σ p, Bad m j p) → BadAny m j :=
  fun x => ⟨x.2.val,x.1,x.2.property⟩

noncomputable def badAnyEquiv (m : ℕ) : (Σ p, Bad m (2*m+1) p) ≃ BadAny m (2*m+1) := by
  apply Equiv.ofBijective (forget _ _)
  constructor
  · rintro ⟨p,⟨F,hp⟩⟩ ⟨q,⟨G,hq⟩⟩ h
    have he : F = G := congrArg Subtype.val h
    subst G
    have := invalid_unique hp hq
    subst q
    rfl
  · rintro ⟨F,p,hp⟩
    exact ⟨⟨p,⟨F,hp⟩⟩,rfl⟩

end HookLean.Young.Loss
