import HookMathlib.DoubleRows
import HookMathlib.Enlarge
import HookMathlib.HookMax

/-!
# Sharp rank-two upper bound

The maximum is bounded by Q of the shorter side. Only an equal pair
after sign normalization can reach it. The sufficient gap criterion
also discharges the hypothesis of the original elementary output bound.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram TauCeti Extremal
open scoped Classical

variable {n a : ℕ}

theorem quartic_bound {μ ν : n.Partition} (ha : a < n) (hμ : rank μ ≤ 2) (hν : rank ν ≤ 2) :
    kronecker μ ν (hookPartition n a ha) ≤ Q a ∧
    (kronecker μ ν (hookPartition n a ha) = Q a → μ = ν) := by
  obtain ⟨δ, hd, h⟩ := upper_by_flow ha hμ hν
  have hl := flow_card_le a δ
  exact ⟨h.trans hl,fun he => hd.mp ((flow_card_eq_iff ..).mp (le_antisymm hl (he ▸ h)))⟩

theorem hookMax_quartic (ha : a < n) : hookMax 2 n a ha ≤ Q (shorter n a) := by
  rw [hookMax_shorter]
  exact hookMax_le _ fun _ _ hμ hν => (quartic_bound _ hμ hν).1

theorem hookMax_quartic_of_size (ha : a < n) (hn : 6*((shorter n a+1)/2)+4 ≤ n) :
    hookMax 2 n a ha = Q (shorter n a) := by
  apply le_antisymm (hookMax_quartic ha)
  rw [hookMax_shorter]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨μ,_,hμ⟩ := witness_exists ht.symm
  rw [← separated_quartic (shorter_lt ha) hμ]
  exact le_hookMax _ hμ.rank.le hμ.rank.le

theorem hook_rows (ha : a < n) :
    (ofPartition (hookPartition n a ha)).rowLens = Extremal.hook n a := by
  rw [hookPartition, ofPartition_toPartition]
  apply List.ext_getElem
  · simp [length_rowLens, colLen_zero_hookDiagram, Extremal.hook]
  intro i hi hj
  rw [get_rowLens, rowLen_hookDiagram]
  rw [length_rowLens, colLen_zero_hookDiagram] at hi
  cases i with
  | zero =>
    simp only [Extremal.hook, List.getElem_cons_zero, ↓reduceIte]
    omega
  | succ i =>
    simp [Extremal.hook, show i+1 ≤ a by omega]

private def rowsDiagram (l : List ℕ) := if h : l.SortedGE then ofRowLens l h else ⊥

private theorem rowsDiagram_rows (D : YoungDiagram) : rowsDiagram D.rowLens = D := by
  rw [rowsDiagram, dite_eq_left (rowLens_sorted D), ofRowLens_to_rowLens_eq_self]

private def valueAt (n : ℕ) (X Y Z : YoungDiagram) :=
  if h : X.card = n ∧ Y.card = n ∧ Z.card = n then
    kronecker (X.toPartition h.1) (Y.toPartition h.2.1) (Z.toPartition h.2.2)
  else 0

/-- Kronecker coefficient on lists of positive decreasing rows of equal sum.
Only the values on such lists are used. -/
def coefficient : Coefficient :=
  fun x y z => valueAt x.sum (rowsDiagram x) (rowsDiagram y) (rowsDiagram z)

theorem coefficient_rows (μ ν ξ : n.Partition) :
    coefficient (ofPartition μ).rowLens (ofPartition ν).rowLens (ofPartition ξ).rowLens =
      kronecker μ ν ξ := by
  rw [coefficient, sum_rowLens_eq_card, card_ofPartition, rowsDiagram_rows, rowsDiagram_rows,
    rowsDiagram_rows, valueAt, dite_eq_left ⟨card_ofPartition _,card_ofPartition _,card_ofPartition _⟩,
    toPartition_ofPartition, toPartition_ofPartition, toPartition_ofPartition]

/-- This is the formerly assumed sufficient direction for the explicit
double hooks in the elementary proof of the output lower bound. -/
theorem equality_case : EqualityCase coefficient := by
  intro A B C D a h₁ h₂ _ h₃ hg
  let x := double A B C D
  let E := doubleEnds (doubleGaps A B C D)
  have he : E.diagram.rowLens = x := double_rows h₁ h₂ C D
  have hc : E.size = x.sum := by rw [← E.card, ← sum_rowLens_eq_card, he]
  let μ := E.shape hc
  have hμ : (ofPartition μ).rowLens = double A B C D := by
    unfold μ
    rw [Ends.of_shape]
    exact he
  have ha : a < x.sum := by unfold x; omega
  have hsep := (separated_iff_double μ ((a+1)/2)).mpr ⟨A,B,C,D,h₁,h₂,hμ,hg⟩
  have hx := coefficient_rows μ μ (hookPartition x.sum a ha)
  rw [hμ, hook_rows, separated_quartic ha hsep] at hx
  exact hx

end HookLean.Young
