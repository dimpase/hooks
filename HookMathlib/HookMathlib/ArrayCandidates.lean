import HookMathlib.Arrays

/-!
# Coordinates for the direct enumeration in Section 3

Fix one diagonal box on each axis. Among the cells with three odd
indices, omit the three lines through that corner. The other cells
split into sign cells and ordinary cells. This file counts the exact
size of that search space before imposing the margin equations.
-/

noncomputable section
namespace HookLean.Young.Arrays
open Paired
open scoped Classical

variable {d e f : ℕ}

def SignCell (p : Cell d e f) : Prop :=
  marked (p.1.2, p.2.1.2, p.2.2.2) = true

/-- The first two parities determine the last parity in a sign cell. -/
private def signEquiv (d e f : ℕ) :
    {p : Cell d e f // SignCell p} ≃ Fin d × Fin e × Fin f × Bool × Bool where
  toFun p := (p.val.1.1, p.val.2.1.1, p.val.2.2.1, p.val.1.2, p.val.2.1.2)
  invFun
    | (i,j,k,s,t) => ⟨((i,s),(j,t),(k,!(s ^^ t))), by cases s <;> cases t <;> rfl⟩
  left_inv := by
    rintro ⟨⟨⟨i,s⟩,⟨j,t⟩,⟨k,u⟩⟩,h⟩
    cases s <;> cases t <;> cases u <;> first | rfl | contradiction
  right_inv _ := rfl

theorem sign_card (d e f : ℕ) :
    Fintype.card {p : Cell d e f // SignCell p} = 4*d*e*f := by
  rw [Fintype.card_congr (signEquiv d e f)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

variable (i : Fin d) (j : Fin e) (k : Fin f)

def Omitted (p : Cell d e f) : Prop :=
  p.1.2 = false ∧ p.2.1.2 = false ∧ p.2.2.2 = false ∧
  ((p.2.1.1 = j ∧ p.2.2.1 = k) ∨ (p.1.1 = i ∧ p.2.2.1 = k) ∨
    (p.1.1 = i ∧ p.2.1.1 = j))

theorem omitted_unsigned {p : Cell d e f} (h : Omitted i j k p) : ¬SignCell p := by
  simp [SignCell, h.1, h.2.1, h.2.2.1, marked]

/-- Count the corner on the first line only. -/
private def lineCell :
    Fin d ⊕ {y : Fin e // y ≠ j} ⊕ {z : Fin f // z ≠ k} → {p // Omitted i j k p}
  | .inl x => ⟨((x,false),(j,false),(k,false)), by simp [Omitted]⟩
  | .inr (.inl y) => ⟨((i,false),(y.val,false),(k,false)), by simp [Omitted]⟩
  | .inr (.inr z) => ⟨((i,false),(j,false),(z.val,false)), by simp [Omitted]⟩

private theorem lineCell_bijective : Function.Bijective (lineCell i j k) := by
  constructor
  · rintro (x | y | z) (x' | y' | z') h <;>
      simp only [lineCell] at h <;> grind
  · rintro ⟨⟨⟨x,s⟩,⟨y,t⟩,⟨z,u⟩⟩,h⟩
    simp only [Omitted] at h
    obtain ⟨rfl,rfl,rfl,h⟩ := h
    by_cases hy : y = j
    · by_cases hz : z = k
      · subst y z
        exact ⟨.inl x, rfl⟩
      · have hx : x = i := by grind
        subst x y
        exact ⟨.inr (.inr ⟨z,hz⟩), rfl⟩
    · have hx : x = i := by grind
      have hz : z = k := by grind
      subst x z
      exact ⟨.inr (.inl ⟨y,hy⟩), rfl⟩

theorem omitted_card :
    Fintype.card {p // Omitted i j k p} = d+e+f-2 := by
  rw [← Fintype.card_of_bijective (lineCell_bijective i j k)]
  simp only [Fintype.card_sum, Fintype.card_subtype_compl (· = j),
    Fintype.card_subtype_compl (· = k), Fintype.card_subtype_eq, Fintype.card_fin]
  have hj := j.isLt
  have hk := k.isLt
  omega

abbrev FreeCell := {p : Cell d e f // ¬SignCell p ∧ ¬Omitted i j k p}

theorem free_card :
    Fintype.card (FreeCell i j k) = 4*d*e*f+2-(d+e+f) := by
  let equiv := Equiv.subtypeSubtypeEquivSubtype (p := fun p => ¬SignCell p)
    (q := Omitted i j k) (omitted_unsigned i j k)
  rw [show Fintype.card (FreeCell i j k) = _ from
    (Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (fun p => ¬SignCell p)
      (fun p => ¬Omitted i j k p))).symm,
    Fintype.card_subtype_compl (fun p : {p : Cell d e f // ¬SignCell p} => Omitted i j k p.val),
    Fintype.card_congr equiv, Fintype.card_subtype_compl SignCell,
    sign_card, omitted_card]
  have ht : Fintype.card (Cell d e f) = 8*d*e*f := by
    simp only [Cell, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    ring
  rw [ht, show 8*d*e*f = 2*(4*d*e*f) by ring]
  have hj := j.isLt
  have hk := k.isLt
  omega

abbrev Candidate (n : ℕ) :=
  ({p : Cell d e f // SignCell p} → Fin 2) × (FreeCell i j k → Fin (n+1))

set_option synthInstance.maxSize 256 in
theorem candidate_card (n : ℕ) :
    Fintype.card (Candidate i j k n) = 2^(4*d*e*f)*(n+1)^(4*d*e*f+2-(d+e+f)) := by
  simp only [Candidate, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    sign_card, free_card]

end HookLean.Young.Arrays
