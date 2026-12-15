import TauCeti.Combinatorics.Young.Partitions

/-!
# The two partitions in Appendix A.2

We keep the fourth parameter of the shape `(x,y,z,1ˡ)` separate, so the
formulas for the three long rows and the column tail also work for
`s = 1`.
-/

namespace HookLean.Appendix
open YoungDiagram

section Shape
variable (x y z l : ℕ) (hxy : y ≤ x) (hyz : z ≤ y) (hz : 0 < z)

/-- Three positive rows followed by `l` singleton rows. -/
def three : YoungDiagram :=
  ofRowLens (x :: y :: z :: List.replicate l 1) (by
    apply List.Pairwise.sortedGE
    simp only [List.pairwise_cons, List.mem_cons, List.mem_replicate, List.pairwise_replicate]
    grind)

theorem rowLens_three :
    (three x y z l hxy hyz hz).rowLens = x :: y :: z :: List.replicate l 1 := by
  apply rowLens_ofRowLens_eq_self
  intro i hi
  simp only [List.mem_cons, List.mem_replicate] at hi
  omega

theorem card_three : (three x y z l hxy hyz hz).card = x+y+z+l := by
  rw [← sum_rowLens_eq_card, rowLens_three]
  simp only [List.sum_cons, List.sum_replicate_nat, mul_one]
  omega

theorem height_three : (three x y z l hxy hyz hz).colLen 0 = l+3 := by
  rw [← length_rowLens, rowLens_three]
  simp

theorem rowLen_three (i : ℕ) :
    (three x y z l hxy hyz hz).rowLen i =
      if i = 0 then x else if i = 1 then y else if i = 2 then z else if i < l+3 then 1 else 0 := by
  rw [← getD_rowLens, rowLens_three, List.getD_eq_getElem?_getD]
  match i with
  | 0 | 1 | 2 => rfl
  | i+3 =>
    by_cases h : i < l <;> simp [h]

end Shape

/-- The repeated argument `α` in the cubic family. -/
def cubicAlpha (s : ℕ) (hs : 0 < s) : Nat.Partition (4*s^2+3*s) :=
  (three (s^2+2*s) (s^2+s) (s^2) (s^2) (by omega) (by omega) (Nat.pow_pos hs)).toPartition
    (by rw [card_three]; omega)

/-- The outer argument `γ` in the cubic family. -/
def cubicGamma (s : ℕ) (hs : 0 < s) : Nat.Partition (8*s^2+6*s) :=
  (three (2*s^2+3*s) (2*s^2+2*s) (2*s^2+s) (2*s^2) (by omega) (by omega)
    (by omega)).toPartition (by rw [card_three]; omega)

theorem height_alpha (s : ℕ) (hs : 0 < s) :
    (ofPartition (cubicAlpha s hs)).colLen 0 = s^2+3 := by
  rw [cubicAlpha, ofPartition_toPartition, height_three]

theorem height_gamma (s : ℕ) (hs : 0 < s) :
    (ofPartition (cubicGamma s hs)).colLen 0 = 2*s^2+3 := by
  rw [cubicGamma, ofPartition_toPartition, height_three]

theorem rowLen_alpha (s : ℕ) (hs : 0 < s) (i : ℕ) :
    (ofPartition (cubicAlpha s hs)).rowLen i =
      if i = 0 then s^2+2*s else if i = 1 then s^2+s else if i = 2 then s^2
      else if i < s^2+3 then 1 else 0 := by
  rw [cubicAlpha, ofPartition_toPartition, rowLen_three]

theorem rowLen_gamma (s : ℕ) (hs : 0 < s) (i : ℕ) :
    (ofPartition (cubicGamma s hs)).rowLen i =
      if i = 0 then 2*s^2+3*s else if i = 1 then 2*s^2+2*s else if i = 2 then 2*s^2+s
      else if i < 2*s^2+3 then 1 else 0 := by
  rw [cubicGamma, ofPartition_toPartition, rowLen_three]

end HookLean.Appendix
