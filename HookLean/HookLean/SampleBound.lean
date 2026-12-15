import HookLean.Sweep

/-!
# Magnitude bounds for the scaled samples and the interpolation sweeps

For a row with |X(a)| ≤ n!, each sample has magnitude at most (n+1)^(4n).
The entire sweep adds at most n bits, since the orders used by one output
point sum to at most n. All bounds include the empty partition.
-/

namespace HookLean.SampleBound
open ClassBound

variable {n : Nat} {X F : Values}

private theorem monomial_bound (a x : Point) (h : ∀ t ∈ x, t ≤ n) :
    (monomial a x).natAbs ≤ (n+1)^a.sum := by
  induction a generalizing x with
  | nil => simp [monomial]
  | cons b bs ih =>
    cases x with
    | nil => simp [monomial]
    | cons t ts =>
      simp only [monomial, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, List.sum_cons,
        Nat.pow_add]
      exact Nat.mul_le_mul
        (Nat.pow_le_pow_left (Nat.le_succ_of_le (h t (by simp))) _)
        (ih ts (fun s hs => h s (List.mem_cons_of_mem _ hs)))

private theorem sum_bound (xs : List Point) (f : Values) (B : Nat)
    (h : ∀ a ∈ xs, (f a).natAbs ≤ B) :
    (xs.map f).sum.natAbs ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
    exact Nat.le_trans (Int.natAbs_add_le _ _)
      (Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb))))

private theorem degree {x : Point} (hx : x ∈ Grid.points n) : x.sum ≤ n := by
  obtain ⟨hl, hw⟩ := Grid.mem_points.mp hx
  exact Nat.le_trans (Grid.sum_le_wt (weights_pos n) (by simpa using hl)) hw

/-- The same bound applies to any partial sum in the scaled Frobenius expansion. -/
theorem expansion_bound (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    {x : Point} (hx : x ∈ Grid.points n)
    {xs : List Point} (hs : xs.Sublist (Grid.layer n n)) :
    (expansion xs (fun a => ((fact n / multiFact a : Nat) : Int) * X a) x).natAbs ≤
      (n+1)^(4*n) := by
  let U := (n+1)^n
  have hf : fact n ≤ U := Nat.le_trans (fact_le_self_pow _) (Nat.pow_le_pow_left (Nat.le_succ n) _)
  have hc : xs.length ≤ U := by
    have hb := box_le_pow (weights n) n
    rw [weights_length] at hb
    exact Nat.le_trans hs.length_le
      (Nat.le_trans (List.length_filter_le _ (Grid.points n)) hb)
  have he : (n+1)^(4*n) = U * (U * U * U) := by
    rw [Nat.mul_comm 4, Nat.pow_mul]
    unfold U
    grind
  rw [he]
  unfold expansion
  apply Nat.le_trans _ (Nat.mul_le_mul_right (U * U * U) hc)
  apply sum_bound
  intro a ha
  have ha' := hs.subset ha
  have hm : (monomial a x).natAbs ≤ U := Nat.le_trans
    (monomial_bound a x (fun _ ht => Grid.coord_le hx ht))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (degree (List.mem_filter.mp ha').1))
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.le_trans (Nat.div_le_self _ _) hf) (Nat.le_trans (hX a ha') hf)) hm

theorem scaled_bound (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    {x : Point} (hx : x ∈ Grid.points n) :
    (scaled n X x).natAbs ≤ (n+1)^(4*n) :=
  expansion_bound hX hx (List.Sublist.refl _)

private theorem to_bits {v i : Nat} (h : v ≤ 2^i * (n+1)^(4*n)) :
    bits v ≤ i + 4*n*bits n + 1 := by
  apply bits_le_of_lt
  have he : 2 ^ (i + 4*n*bits n) = 2^i * (2^bits n)^(4*n) := by
    rw [Nat.pow_add, Nat.mul_comm (4*n), Nat.pow_mul]
  apply Nat.lt_of_le_of_lt h
  have hi : 2^i * (n+1)^(4*n) ≤ 2 ^ (i + 4*n*bits n) := by
    rw [he]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (lt_two_pow_bits n) _)
  apply Nat.lt_of_le_of_lt hi
  rw [Nat.pow_succ, Nat.mul_two]
  exact Nat.lt_add_of_pos_right (Nat.pow_pos (by decide))

/-- A uniform polynomial magnitude-bit budget for input samples. -/
theorem scaled_bits (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    {x : Point} (hx : x ∈ Grid.points n) :
    bits (scaled n X x).natAbs ≤ 4*n*bits n + 1 := by
  simpa using to_bits (n := n) (i := 0) (v := (scaled n X x).natAbs)
    (by simpa using scaled_bound hX hx)


/-- For any segment of passes starting at i, the increase in magnitude bits
is at most the sum of x's coordinates from i onwards. -/
theorem sweep_bound (B : Nat) (hF : ∀ x ∈ Grid.points n, (F x).natAbs ≤ B)
    (i r : Nat) {x : Point} (hx : x ∈ Grid.points n) :
    (read (sweep (Grid.points n) F i r) x).natAbs ≤ 2^(x.drop i).sum * B := by
  induction r generalizing x i with
  | zero =>
    rw [sweep, read_tabulate _ _ hx]
    exact Nat.le_trans (hF x hx) (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  | succ r ih =>
    rw [sweep, read_tabulate _ _ hx, axis]
    cases hj : x[i]? with
    | none =>
      have hi := List.getElem?_eq_none_iff.mp hj
      simp only
      simpa only [List.drop_eq_nil_of_le hi, List.drop_eq_nil_of_le (Nat.le_succ_of_le hi)]
        using ih (i+1) hx
    | some k =>
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hj
      simp only [fastDiff_eq, List.drop_eq_getElem_cons hi, hget, List.sum_cons, Nat.pow_add,
        Nat.mul_assoc]
      apply diff_abs_bound
      intro t _ ht
      have ht' := Grid.set_mem_points hx hj (show t ≤ k by omega)
      simpa only [List.drop_set_of_lt (Nat.lt_succ_self i)] using ih (i+1) ht'

private theorem suffix_bound {x : Point} (i : Nat) (hx : x ∈ Grid.points n) :
    (x.drop i).sum ≤ n := by
  have hd := degree hx
  have he := congrArg List.sum (List.take_append_drop i x)
  rw [List.sum_append] at he
  omega

private theorem sample_bound (h : SamplesFor n F X)
    (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    (x : Point) (hx : x ∈ Grid.points n) : (F x).natAbs ≤ (n+1)^(4*n) := by
  rw [h x hx]
  exact scaled_bound hX hx

/-- Every intermediate memoized entry fits in the same bit budget. -/
theorem sweep_bits (h : SamplesFor n F X)
    (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    (i r : Nat) {x : Point} (hx : x ∈ Grid.points n) :
    bits (read (sweep (Grid.points n) F i r) x).natAbs ≤ n + 4*n*bits n + 1 := by
  have hm := sweep_bound _ (sample_bound h hX) i r hx
  exact to_bits (Nat.le_trans hm
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (suffix_bound i hx))))


/-- Row d visited by triangle after d calls of adjacent. -/
def triangleRow : Nat → List Int → List Int
  | 0, xs => xs
  | d+1, xs => triangleRow d (adjacent xs)

private theorem triangleRow_bound (d B : Nat) (xs : List Int)
    (h : ∀ v ∈ xs, v.natAbs ≤ B) :
    ∀ y ∈ triangleRow d xs, y.natAbs ≤ 2^d * B := by
  induction d generalizing xs B with
  | zero => simpa [triangleRow] using h
  | succ d ih =>
    rw [triangleRow, Nat.pow_succ, Nat.mul_assoc]
    apply ih
    intro z hz
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz
    unfold adjacent at *
    rw [List.getElem_zipWith, Nat.two_mul]
    exact Nat.le_trans (Int.natAbs_sub_le _ _)
      (Nat.add_le_add (h _ (List.mem_of_mem_tail (List.getElem_mem _))) (h _ (List.getElem_mem _)))

/-- This bound also covers every entry in a temporary difference triangle
during an axis pass, before only its apex is inserted into the next map. -/
theorem triangle_bits (h : SamplesFor n F X)
    (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    (i r : Nat) {x : Point} (hx : x ∈ Grid.points n)
    {k d : Nat} (hk : x[i]? = some k) (hd : d ≤ k)
    {y : Int} (hy : y ∈ triangleRow d (samples k
      (fun t => read (sweep (Grid.points n) F (i+1) r) (x.set i t)) 0)) :
    bits y.natAbs ≤ n + 4*n*bits n + 1 := by
  have ht : ∀ z ∈ samples k (fun t =>
      read (sweep (Grid.points n) F (i+1) r) (x.set i t)) 0,
      z.natAbs ≤ 2^(x.drop (i+1)).sum * (n+1)^(4*n) := by
    intro z hz
    obtain ⟨t, hmem, rfl⟩ := List.mem_map.mp hz
    have hle : 0+t ≤ k := by have := List.mem_range.mp hmem; omega
    have ha := Grid.set_mem_points hx hk hle
    simpa only [List.drop_set_of_lt (Nat.lt_succ_self i)] using
      sweep_bound _ (sample_bound h hX) (i+1) r ha
  have hb := triangleRow_bound d _ _ ht y hy
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hk
  have hs := suffix_bound i hx
  rw [List.drop_eq_getElem_cons hi, hget, List.sum_cons] at hs
  rw [← Nat.mul_assoc, ← Nat.pow_add] at hb
  exact to_bits (Nat.le_trans hb (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (show d + (x.drop (i+1)).sum ≤ n by omega))))

end HookLean.SampleBound
