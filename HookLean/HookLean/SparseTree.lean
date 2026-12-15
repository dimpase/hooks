import HookLean.SparseBlock

/-!
# Sparse balanced product of consecutive digit matrices

The left subtree acts first. Its stored nonzero outputs give the
incoming columns needed on the right. Each subtree is multiplied
before combining the two matrices. No dense boxes are allocated.
-/

namespace HookLean.Sparse
open Carry Std

variable {m : Nat}

def leaf (A : List (Column m)) (b : Vec m) (j : Nat) (x : Key m) : States m :=
  extract b j (columns (residual b j) (active A j) (unit x))

def product (A : List (Column m)) (b : Vec m) (j t : Nat) (xs : List (Key m)) : Matrix m :=
  if _h : t ≤ 1 then
    if t = 0 then build xs unit else build xs (leaf A b j)
  else
    let s := t/2
    let M := product A b j s xs
    let N := product A b (j+s) (t-s) (outputs M)
    compose M N
termination_by t
decreasing_by all_goals omega

theorem product_represents (A : List (Column m)) (b : Vec m) (j t : Nat)
    (xs : List (Key m)) {x : Key m} (hx : x ∈ xs) :
    Represents A b j t (product A b j t xs) x := by
  rw [product]
  split
  · next h =>
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · exact ⟨_,build_get hx unit,fun _ _ => rfl⟩
    · refine ⟨_,build_get hx (leaf A b j),?_⟩
      intro w hw
      rw [leaf, extract_value]
      exact columns_agree (active A j)
        (show Agrees (residual b j) (unit x) (basis x) from fun _ _ => rfl) _
          (pick_inside hw)
  · next h =>
    have hl := product_represents A b j (t/2) xs hx
    have hr := fun y hy => product_represents A b (j+t/2) (t-t/2)
      (outputs (product A b j (t/2) xs)) (x := y) hy
    have hc := compose_represents hl hr
    rw [Nat.add_sub_of_le (Nat.div_le_self t 2)] at hc
    exact hc
termination_by t
decreasing_by all_goals omega

def entry (A : List (Column m)) (b : Vec m) (t : Nat) : Int :=
  let z := Vector.ofFn (zero : Vec m)
  value (column (product A b 0 t [z]) z) zero

theorem entry_eq (A : List (Column m)) (b : Vec m) (t : Nat) :
    entry A b t = table A b t zero := by
  let z := Vector.ofFn (zero : Vec m)
  have he : basis z = start := funext fun w => initial_agrees_unrestricted w
  obtain ⟨T,ht,hc⟩ := product_represents A b 0 t [z] (x := z) List.mem_cons_self
  rw [he, run_zero] at hc
  dsimp only [entry, column]
  rw [HashMap.getD_eq_getD_getElem?, ht, Option.getD_some]
  exact hc _ (fun _ => Nat.zero_le _)
where
  initial_agrees_unrestricted (w : Vec m) :
      value (initial m) w = start w := initial_agrees w w (fun _ => Nat.le_refl _)

open Paired

def term (a b c : Axis) (n : Nat) : Int :=
  phase a b c * entry (system a.length b.length c.length) (rhs a b c) (n.log2+1)

/-- One sparse balanced product per permutation triple. -/
def balanced (a b c : Axis) : Int :=
  sumPlans a b c (fun x y z => term x y z (size a))

theorem balanced_eq (a b c : Axis) : balanced a b c = signedFormula a b c (size a) := by
  simp only [balanced, term, entry_eq, signedFormula, Paired.contribution]

end HookLean.Sparse
