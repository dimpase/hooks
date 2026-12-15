import HookMathlib.ClassSize

/-!
# Character magnitudes from orthogonality

For an integer-valued row the sum of the squares over the group is
the group order when the row has character norm one. Retaining all
terms from a single class gives the pointwise bound by the square
root of the centralizer order.
-/

namespace HookLean.Symmetric

open Equiv

/-- Character norm one with the denominator cleared. -/
def normalized (n : Nat) (X : List Nat → Int) : Prop :=
  (∑ g : Perm (Fin n), (X (idx g)) ^ 2) = (fact n : Int)

variable {n : Nat} {X Y Z : List Nat → Int}

/-- A single fiber contributes its class size times a square. -/
theorem fiber_square_bound (h : normalized n X) (a : List Nat) (ha : a ∈ Grid.layer n n) :
    ClassBound.classSize n a * (X a).natAbs ^ 2 ≤ fact n := by
  have he :
      (∑ g : Perm (Fin n) with idx g = a, (X (idx g)) ^ 2) =
        ∑ g : Perm (Fin n) with idx g = a, (X a) ^ 2 := by
    apply Finset.sum_congr rfl
    intro g hg
    rw [(Finset.mem_filter.mp hg).2]
  have hs : (∑ g : Perm (Fin n) with idx g = a, (X (idx g)) ^ 2) ≤ (fact n : Int) := by
    rw [← show (∑ g : Perm (Fin n), (X (idx g)) ^ 2) = (fact n : Int) from h]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)
  rw [he, Finset.sum_const, card_fiber ha, nsmul_eq_mul] at hs
  rw [← Int.ofNat_le, Int.natCast_mul, Int.natCast_pow, Int.natAbs_sq]
  exact hs

/-- The sharp pointwise consequence of a norm-one hypothesis. -/
theorem centralizer_square_bound (h : normalized n X) (a : List Nat)
    (ha : a ∈ Grid.layer n n) : (X a).natAbs ^ 2 ≤ ClassBound.z a := by
  obtain ⟨hl, hw, _⟩ := Grid.mem_layer.mp ha
  have he := ClassBound.classSize_mul_z hl hw
  have hpos : 0 < ClassBound.classSize n a :=
    Nat.pos_of_dvd_of_pos (dvd_of_mul_right_eq _ he) (fact_pos n)
  exact Nat.le_of_mul_le_mul_left ((fiber_square_bound h a ha).trans_eq he.symm) hpos

theorem square_bound (h : normalized n X) (a : List Nat)
    (ha : a ∈ Grid.layer n n) : (X a).natAbs ^ 2 ≤ fact n := by
  obtain ⟨hl, hw, _⟩ := Grid.mem_layer.mp ha
  exact (centralizer_square_bound h a ha).trans
    (Nat.le_of_dvd (fact_pos n) (ClassBound.z_dvd_fact hl hw))

theorem row_bound (h : normalized n X) (a : List Nat)
    (ha : a ∈ Grid.layer n n) : (X a).natAbs ≤ fact n :=
  ClassBound.le_of_square_le (square_bound h a ha)

/-- An explicit bit bound using only row normalization for the three inputs. -/
theorem bits_of_orthogonality (j : Nat) (hn : 0 < n)
    (hX : normalized n X) (hY : normalized n Y) (hZ : normalized n Z) :
    ClassBound.bits (ClassBound.numerator ((Grid.layer n n).take j)
        (ClassBound.classSize n) X Y Z).natAbs ≤ 4 * n * ClassBound.bits n :=
  symmetric_prefix_bits j hn (row_bound hX) (row_bound hY) (row_bound hZ)

end HookLean.Symmetric
