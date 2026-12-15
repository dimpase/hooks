import HookLean.PackedWork

/-!
# Quadratic multiplication in a balanced tree

For a list of L leaves, the sum of the squares of the internal block
lengths is at most 3 L². This includes the odd splits in the executable
algorithm. We can add the price of a quadratic scalar multiplier to
the existing bounds on access, addition and bookkeeping.
-/

namespace HookLean.TreeWork
open Products Paired StateBound

variable {q : Nat}

/-- The data component does not depend on prices, and the cost is additive
in the price, so multiplication and overhead can be bounded separately. -/
theorem compute_add (f g p : Nat → Nat) (hp : ∀ s, p s = f s + g s) (N : Nat)
    (ms : List (Mat q)) :
    (compute p N ms).2 = (compute f N ms).2 + (compute g N ms).2 := by
  fun_induction compute p N ms with
  | case1 ms h => rw [compute, compute, dite_eq_left h, dite_eq_left h]; rfl
  | case2 ms h k hi lo ih₁ ih₂ =>
    dsimp only [hi, lo, k] at *
    rw [ih₁, ih₂, hp, Nat.mul_add, compute.eq_def f N ms, compute.eq_def g N ms, dite_eq_right h,
      dite_eq_right h]
    dsimp only
    ac_rfl

private theorem split_squares (x y : Nat) (hu : x ≤ y) (hv : y ≤ 2*x) :
    3*y^2 + 3*x^2 + (x+y)^2 ≤ 3*(x+y)^2 := by
  have hx := Nat.mul_le_mul_left x hu
  have hy := Nat.mul_le_mul_right y hv
  rw [Nat.mul_assoc] at hy
  rw [Nat.pow_two, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add,
    Nat.mul_comm y x]
  omega

/-- The price of multiplication at width s is C s². -/
def squarePrice (C s : Nat) := C*s*s

theorem compute_square (C N : Nat) (ms : List (Mat q)) :
    (compute (squarePrice C) N ms).2 ≤ q^3 * (C*(N+2)^2) * (3*ms.length^2) := by
  fun_induction compute (squarePrice C) N ms with
  | case1 => exact Nat.zero_le _
  | case2 ms h k hi lo ih₁ ih₂ =>
    dsimp only [hi, lo, k] at *
    have node : q^3 * squarePrice C (precision N ms.length) =
        q^3 * (C*(N+2)^2) * ms.length^2 := by
      simp only [squarePrice, precision, Nat.pow_two]
      ac_rfl
    rw [node]
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add ih₁ ih₂) _) ?_
    rw [← Nat.mul_add, ← Nat.mul_add, List.length_drop, List.length_take,
      Nat.min_eq_left (by omega : ms.length/2 ≤ ms.length)]
    apply Nat.mul_le_mul_left
    have hs := split_squares (ms.length/2) (ms.length-ms.length/2) (by omega) (by omega)
    rwa [Nat.add_sub_of_le (by omega : ms.length/2 ≤ ms.length)] at hs

def squareFactor (C k : Nat) := C * (8*k^3+3*k+2)^2 * 3

theorem term_square (C k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (term (squarePrice C) k hk a b c n).2 ≤
      ((8*k^2)^(2*(a.length+b.length+c.length)))^3 * (squareFactor C k * (bits n)^2) := by
  let A := system a.length b.length c.length
  let ms := matrices (box (8*k^2) _) A (rhs a b c) (bits n)
  have h := compute_square C A.length ms
  have hm : ms.length = bits n := by simp only [ms, matrices, List.length_map, List.length_range]
  rw [hm, Nat.mul_assoc, ← Nat.mul_assoc (C*_) 3] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right
      (column_count _ _ _ k hd he hf) 2) 2)))))

theorem all_square (C k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    allWork (squarePrice C) k hk a b c n ≤
      2^(72*k+bits k*(39*k)) * (squareFactor C k * (bits n)^2) := by
  unfold allWork
  refine Nat.le_trans (Dense.sum_map_le _ _
    (((8*k^2)^(2*(a.length+b.length+c.length)))^3 * (squareFactor C k * (bits n)^2)) ?_) ?_
  · intro p h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hw := term_square C k hk x.2 y.2 z.2
      (by rw [plan_rank hx]; exact hd) (by rw [plan_rank hy]; exact he)
      (by rw [plan_rank hz]; exact hf) n
    rw [plan_rank hx, plan_rank hy, plan_rank hz] at hw
    exact hw
  · rw [triple_count, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (cubic_rank_factor _ _ _ _ hk hd he hf)

end HookLean.TreeWork
