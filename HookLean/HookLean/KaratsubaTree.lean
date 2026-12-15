import HookLean.Karatsuba
import HookLean.QuadraticTree

/-!
# Cost of the three-product recursion in the balanced matrix tree

If a block has at most 2^d digits, each child has at most 2^(d-1)
digits. At each level the two child budgets use two thirds of the
parent budget. The other third covers the matrix multiplication.
No power-of-two padding of the matrix sequence is required.
-/

namespace HookLean.TreeWork
open Products Paired StateBound

def kara (s : Nat) := 3^bits s
def karaPrice (C s : Nat) := C * kara s

theorem le_kara (s : Nat) : s ≤ kara s :=
  Nat.le_trans (Nat.le_of_lt (Input.lt_capacity s)) (Nat.pow_le_pow_left (by decide) _)

theorem kara_le_square {s : Nat} (hs : 0 < s) : kara s ≤ (2*s)^2 := by
  have ht : 2^bits s ≤ 2*s := by
    rw [bits, Nat.pow_succ, Nat.mul_comm 2 s]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hs))
  have hm : 3^bits s ≤ (2^2)^bits s := Nat.pow_le_pow_left (by decide) _
  rw [← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul] at hm
  exact Nat.le_trans hm (Nat.pow_le_pow_left ht _)

theorem kara_precision (N : Nat) {t d : Nat} (ht : 0 < t) (hd : t ≤ 2^d) :
    kara (precision N t) ≤ kara (N+2) * 3^d := by
  have h : precision N t < 2^(bits (N+2) + d) := by
    rw [Nat.pow_add, precision]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (Input.lt_capacity _) ht)
      (Nat.mul_le_mul_left _ hd)
  rw [kara, kara, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.log2_lt (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < N+2) ht))).mpr h

private theorem tree_step {X a b z d : Nat} (ha : a ≤ 3*(X*3^d))
    (hb : b ≤ 3*(X*3^d)) (hz : z ≤ X*3^(d+1)) :
    a+b+z ≤ 3*(X*3^(d+1)) := by
  rw [Nat.pow_succ, ← Nat.mul_assoc X] at hz ⊢
  omega

theorem compute_kara {q : Nat} (C N d : Nat) (ms : List (Mat q)) (hm : ms.length ≤ 2^d) :
    (compute (karaPrice C) N ms).2 ≤ 3*(q^3 * (C * kara (N+2)) * 3^d) := by
  induction d generalizing ms with
  | zero =>
    rw [compute, dite_eq_left (show ms.length ≤ 1 from hm)]
    exact Nat.zero_le _
  | succ d ih =>
    rw [compute]
    split
    · exact Nat.zero_le _
    · next hh =>
      dsimp only
      have h := kara_precision N (by omega : 0 < ms.length) hm
      rw [Nat.pow_succ] at hm
      refine tree_step (ih _ (by rw [List.length_drop]; omega))
        (ih _ (by rw [List.length_take]; omega)) ?_
      rw [karaPrice, Nat.mul_assoc (q^3), Nat.mul_assoc C]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)

def karaFactor (C k : Nat) := 3 * C * (2*(8*k^3+3*k+2))^2

theorem term_kara (C k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (term (karaPrice C) k hk a b c n).2 ≤
      ((8*k^2)^(2*(a.length+b.length+c.length)))^3 * (karaFactor C k * kara (bits n)) := by
  let A := system a.length b.length c.length
  let ms := matrices (box (8*k^2) _) A (rhs a b c) (bits n)
  have hm : ms.length = bits n := by simp only [ms, matrices, List.length_map, List.length_range]
  have h := compute_kara C A.length (bits (bits n)) ms
    (by rw [hm]; exact Nat.le_of_lt (Input.lt_capacity _))
  have hu : kara (A.length + 2) ≤ (2*(8*k^3+3*k+2))^2 :=
    Nat.le_trans (kara_le_square (by omega)) (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (column_count _ _ _ _ hd he hf) 2)) _)
  refine Nat.le_trans h (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)))) ?_)
  unfold karaFactor kara
  exact Nat.le_of_eq (by ac_rfl)

theorem all_kara (C k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    allWork (karaPrice C) k hk a b c n ≤
      2^(72*k+bits k*(39*k)) * (karaFactor C k * kara (bits n)) := by
  unfold allWork
  refine Nat.le_trans (Dense.sum_map_le _ _
    (((8*k^2)^(2*(a.length+b.length+c.length)))^3 * (karaFactor C k * kara (bits n))) ?_) ?_
  · intro p h
    obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hw := term_kara C k hk x.2 y.2 z.2
      (by rw [plan_rank hx]; exact hd) (by rw [plan_rank hy]; exact he)
      (by rw [plan_rank hz]; exact hf) n
    rw [plan_rank hx, plan_rank hy, plan_rank hz] at hw
    exact hw
  · rw [triple_count, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (cubic_rank_factor _ _ _ _ hk hd he hf)

private theorem growth (d : Nat) : (d+3)*3^d ≤ 3*4^d := by
  induction d with
  | zero => decide
  | succ d ih =>
    calc
      _ = ((d+1+3)*3)*3^d := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ ((d+3)*4)*3^d := Nat.mul_le_mul_right _ (by omega)
      _ = ((d+3)*3^d)*4 := by ac_rfl
      _ ≤ 3*4^d*4 := Nat.mul_le_mul_right 4 ih
      _ = 3*4^(d+1) := by rw [Nat.pow_succ, Nat.mul_assoc]

/-- The factor 3^b(L) is little-o of L². The explicit threshold
works for any constant, including the whole fixed-rank factor. -/
theorem kara_subquadratic {L C : Nat} (h : 2^(12*C) ≤ L) :
    C * kara L < L^2 := by
  have hL := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h
  have hd : 12*C < bits L := Nat.lt_of_not_ge (fun he =>
    Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right (by decide) he) h)
      (Input.lt_capacity L))
  have ht : 2^bits L ≤ 2*L := by
    rw [bits, Nat.pow_succ, Nat.mul_comm 2 L]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le (Nat.ne_of_gt hL))
  have hu : 4^bits L ≤ (2*L)^2 := by
    rw [show 4 = 2^2 from rfl, ← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
    exact Nat.pow_le_pow_left ht _
  have hf : 12*(C * kara L) < 12*L^2 := calc
    _ = (12*C)*3^bits L := by rw [kara, Nat.mul_assoc]
    _ < (bits L+3)*3^bits L := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
    _ ≤ 3*4^bits L := growth _
    _ ≤ 3*(2*L)^2 := Nat.mul_le_mul_left _ hu
    _ = 12*L^2 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
  omega

end HookLean.TreeWork
