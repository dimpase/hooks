import HookLean.Carry
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Fintype.Pi

/-!
# From the bit enumeration to bounded column values

A formal monomial records the vector of totals as its exponent and the
assignment sign as its coefficient. This lets us rearrange the factors
of the bit enumeration by variable while keeping all multiplicities.
The reindexing within a column is the usual binary bijection.
-/

noncomputable section

namespace HookLean.Young.Binary
open Carry

variable {m : ℕ} {I : Type}

/-- Active digits of a variable at depth `j`. Marked variables have only
their units digit. -/
def width (j : ℕ) (v : Column m) : ℕ := if v.marked then min j 1 else j

abbrev Values (v : I → Column m) (j : ℕ) := (i : I) → Fin (2 ^ width j (v i))
abbrev Words (v : I → Column m) (j : ℕ) := (i : I) → Fin (width j (v i)) → Fin 2

/-- Pack the digits at each label, least significant first. -/
def pack (v : I → Column m) (j : ℕ) : Words v j ≃ Values v j :=
  Equiv.piCongrRight (fun _ => finFunctionFinEquiv)

theorem pack_apply (v : I → Column m) (j : ℕ) (b : Words v j) (i : I) :
    (pack v j b i).val = ∑ t, (b i t).val * 2 ^ t.val := rfl

theorem unpack_apply (v : I → Column m) (j : ℕ) (x : Values v j) (i : I)
    (t : Fin (width j (v i))) :
    ((pack v j).symm x i t).val = digit (x i).val t.val := rfl

section GeneratingFunction

private abbrev Series (m : ℕ) := AddMonoidAlgebra ℤ (Vec m)

private def terms (xs : List (Item m)) : Series m :=
  (xs.map fun x => AddMonoidAlgebra.single x.1 x.2).sum

private def atom (v : Column m) : Series m :=
  AddMonoidAlgebra.single v.coeff v.sign

private def bitFactor (j : ℕ) (v : Column m) : Series m :=
  if j == 0 || !v.marked then 1 + atom v ^ (2^j : ℕ) else 1

private def binaryFactor (a : Series m) (k : ℕ) : Series m :=
  ∏ t : Fin k, (1 + a ^ (2^t.val : ℕ))

private def columnFactor (j : ℕ) (v : Column m) : Series m :=
  binaryFactor (atom v) (width j v)

private theorem terms_coeff (xs : List (Item m)) (w : Vec m) :
    (terms xs).coeff w = histogram xs w := by
  induction xs with
  | nil => simp [terms, histogram]
  | cons x xs ih =>
    unfold terms histogram at *
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, ih, atTotal, funext_iff]

private theorem terms_select (v : Column m) (q : ℕ) (h : q = 1 ∨ v.marked = false)
    (xs : List (Item m)) :
    terms (xs.map (select q v)) = atom v ^ q * terms xs := by
  have hs : v.sign ^ q = v.sign := by
    rcases h with rfl | h
    · exact pow_one _
    · simp [Column.sign, h]
  induction xs with
  | nil => simp [terms]
  | cons x xs ih =>
    unfold terms at *
    simp only [List.map_cons, List.sum_cons, mul_add, ih]
    congr 1
    have ht : (fun i => x.1 i + q * v.coeff i) = q • v.coeff + x.1 := by
      funext i
      simp [add_comm]
    simp only [select, atom, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      ht, hs]

private theorem terms_step (A : List (Column m)) (j : ℕ) (xs : List (Item m)) :
    terms ((active A j).foldr (branch (2^j)) xs) =
      (A.map (bitFactor j)).prod * terms xs := by
  unfold active
  induction A with
  | nil => simp
  | cons v vs ih =>
    rw [List.filter_cons, List.map_cons, List.prod_cons]
    split
    next h =>
      have he : (2^j : ℕ) = 1 ∨ v.marked = false := by
        simp at h
        rcases h with rfl | h
        · exact Or.inl (pow_zero _)
        · exact Or.inr h
      have hadd (l k : List (Item m)) : terms (l ++ k) = terms l + terms k := by
        simp only [terms, List.map_append, List.sum_append]
      rw [List.foldr_cons, branch, hadd, terms_select v _ he, ih, bitFactor, ite_eq_left h,
        mul_assoc, add_mul, one_mul]
    next h => rw [bitFactor, ite_eq_right h, one_mul, ih]

private theorem columnFactor_succ (v : Column m) (j : ℕ) :
    columnFactor (j+1) v = bitFactor j v * columnFactor j v := by
  have hs (k : ℕ) : binaryFactor (atom v) (k+1) =
      (1 + atom v ^ (2^k : ℕ)) * binaryFactor (atom v) k := by
    rw [binaryFactor, Fin.prod_univ_castSucc, mul_comm]
    rfl
  cases hm : v.marked
  · simpa [columnFactor, width, bitFactor, hm] using hs j
  · cases j <;> simp [columnFactor, width, bitFactor, hm, hs]

private theorem columnFactor_eq (v : Column m) (j : ℕ) :
    columnFactor j v = ∑ x : Fin (2 ^ width j v), atom v ^ x.val := by
  let f (t : Fin (width j v)) (b : Fin 2) := atom v ^ (b.val * 2 ^ t.val)
  calc
    columnFactor j v = ∏ t, ∑ b, f t b := by simp [columnFactor, binaryFactor, f, Fin.sum_univ_two]
    _ = ∑ b : Fin (width j v) → Fin 2, ∏ t, f t (b t) := Fintype.prod_sum f
    _ = _ := Fintype.sum_equiv finFunctionFinEquiv _ _ fun b => by
      simp only [f, Finset.prod_pow_eq_pow_sum, finFunctionFinEquiv_apply]

variable [Fintype I] [DecidableEq I]

private theorem terms_assignments (l : List I) (hn : l.Nodup) (ha : ∀ i, i ∈ l)
    (v : I → Column m) (j : ℕ) :
    terms (assignments (l.map v) j) = ∏ i, columnFactor j (v i) := by
  have hl : l.toFinset = Finset.univ := by ext i; simp [ha]
  induction j with
  | zero =>
    have hz (a : Series m) : binaryFactor a 0 = 1 := by simp [binaryFactor]
    simp [assignments, terms, columnFactor, width, hz]
    rfl
  | succ j ih =>
    rw [assignments, terms_step, List.map_map, ← List.prod_toFinset _ hn, hl, ih,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (columnFactor_succ (v i) j).symm

end GeneratingFunction

variable [Fintype I] {v : I → Column m} {j : ℕ}

/-- The vector of left hand sides for a choice of all column values. -/
def total (v : I → Column m) {j : ℕ} (x : Values v j) : Vec m :=
  fun r => ∑ i, (x i).val * (v i).coeff r

/-- Each occupied sign cell contributes minus one. -/
def weight (v : I → Column m) {j : ℕ} (x : Values v j) : ℤ :=
  (-1 : ℤ) ^ ∑ i, (v i).marked.toNat * (x i).val

private theorem term_values (x : Values v j) :
    (∏ i, atom (v i) ^ (x i).val) =
      AddMonoidAlgebra.single (total v x) (weight v x) := by
  have ht : (∑ i, (x i).val • (v i).coeff) = total v x := by
    funext r
    simp [total, Finset.sum_apply]
  have hw : (∏ i, (v i).sign ^ (x i).val) = weight v x := by
    rw [weight, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    cases h : (v i).marked <;> simp [Column.sign, h]
  simp only [atom, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.prod_single, ht, hw]

open scoped Classical in
/-- The executable exhaustive enumeration has exactly the signed multiplicities
of bounded values, including when distinct labels have the same column. -/
theorem histogram_eq [DecidableEq I] (l : List I) (hn : l.Nodup) (ha : ∀ i, i ∈ l)
    (v : I → Column m) (j : ℕ) (w : Vec m) :
    histogram (assignments (l.map v) j) w =
      ∑ x : Values v j, if total v x = w then weight v x else 0 := by
  classical
  rw [← terms_coeff, terms_assignments l hn ha v j]
  simp only [columnFactor_eq, Fintype.prod_sum, AddMonoidAlgebra.coeff_sum, Finset.sum_apply',
    term_values, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

end HookLean.Young.Binary
