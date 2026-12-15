import HookLean.Paired
import HookLean.Products

/-!
# Carry dimensions for the actual paired equations

Rows are indexed from zero. Row 2i imposes a total on two planes. Row
2i+1 imposes a cap on the even plane and includes one slack. The two
types have respectively at most 8k² and 4k²+1 nonzero coefficients.
This supplies the bound required by the matrix product theorem.
-/

namespace HookLean.StateBound

open HookLean.Paired
open HookLean.Carry

private def total {α : Type} (xs : List α) (f : α → Nat) : Nat := (xs.map f).sum

private theorem total_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem total_pairs {α β : Type} (xs : List α) (ys : List β) (f : α × β → Nat) :
    total (pairs xs ys) f = total xs (fun x => total ys (fun y => f (x,y))) := by
  unfold total pairs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, ih, List.map_cons, List.sum_cons]

private theorem first {α β : Type} (xs : List α) (ys : List β) (f : α → Nat) :
    total (pairs xs ys) (fun p => f p.1) = ys.length * total xs f := by
  rw [total_pairs]
  dsimp only
  unfold total
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      Nat.mul_add, List.map_const', List.sum_replicate_nat]

private theorem second {α β : Type} (xs : List α) (ys : List β) (f : β → Nat) :
    total (pairs xs ys) (fun p => f p.2) = xs.length * total ys f := by
  rw [total_pairs]
  dsimp only
  unfold total
  rw [List.map_const', List.sum_replicate_nat]

/-- Number of patterns using one coordinate of a given row pair. -/
private def multiplicity (r : Nat) := if r % 2 = 0 then 8 else 4

private def incidence (r i : Nat) := if r/2 = i then multiplicity r else 0

private theorem choices (r i : Nat) :
    4 * (hits r i false).toNat + 4 * (hits r i true).toNat = incidence r i := by
  by_cases h₀ : r = 2*i
  · have h : r/2 = i := by omega
    have he : r%2 = 0 := by omega
    simp [hits, incidence, multiplicity, h, he, beq_iff_eq.mpr h₀]
  · by_cases h₁ : r = 2*i+1
    · have h : r/2 = i := by omega
      have he : r%2 ≠ 0 := by omega
      simp [hits, incidence, multiplicity, h, he, beq_iff_eq.mpr h₁, beq_false_of_ne h₀]
    · have h : r/2 ≠ i := by omega
      simp [hits, incidence, h, beq_false_of_ne h₀, beq_false_of_ne h₁]

private theorem pattern_bound {m : Nat} (r : Fin m) (t : Nat × Nat × Nat) :
    total patterns (fun s => (cell m t s).coeff r) ≤
      incidence r.val t.1 + incidence r.val t.2.1 + incidence r.val t.2.2 := by
  let bound (s : Pattern) :=
    (hits r.val t.1 s.1).toNat + (hits r.val t.2.1 s.2.1).toNat +
      (hits r.val t.2.2 s.2.2).toNat
  have h (x y z : Bool) : (x || y || z).toNat ≤ x.toNat + y.toNat + z.toNat := by
    cases x <;> cases y <;> cases z <;> decide
  apply Nat.le_trans (total_le _ _ bound (fun _ => h _ _ _))
  rw [← choices, ← choices, ← choices]
  simp only [total, patterns, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, bound]
  omega

private theorem range_weight (n j offset cost : Nat) :
    total (List.range n) (fun i => if j = offset + i then cost else 0) =
      if offset ≤ j ∧ j < offset+n then cost else 0 := by
  induction n with
  | zero => simp [total]; omega
  | succ n ih =>
    unfold total at *
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil]
    split <;> split <;> split <;> omega

private theorem incidence_shift (r offset n : Nat) :
    total ((List.range n).map (offset + ·)) (incidence r) =
      if offset ≤ r/2 ∧ r/2 < offset+n then multiplicity r else 0 := by
  rw [← range_weight]
  simp only [total, List.map_map, Function.comp_def, incidence]

private theorem incidence_zero (r n : Nat) :
    total (List.range n) (incidence r) =
      if r/2 < n then multiplicity r else 0 := by
  simpa using incidence_shift r 0 n

private theorem slack_sum (n m : Nat) (r : Fin m) (hr : r.val < 2*n) :
    rowSum ((List.range n).map (slack m)) r = if r.val%2 = 0 then 0 else 1 := by
  have h : (fun i => (slack m i).coeff r) =
      (fun i => if r.val / 2 = 0 + i then (if r.val%2 = 0 then 0 else 1) else 0) := by
    funext i
    by_cases hx : r.val = 2*i+1
    · have hd : r.val / 2 = 0 + i := by omega
      have he : r.val%2 ≠ 0 := by omega
      rw [ite_eq_left hd, ite_eq_right he]
      simp [slack, hx]
    · have hz : (slack m i).coeff r = 0 := by simp [slack, hx]
      rw [hz]
      split <;> (try split) <;> omega
  simp only [rowSum, List.map_map, Function.comp_def, h]
  rw [← total, range_weight, ite_eq_left (by omega)]

/-- Only one of the three ranges of row pairs can contribute. -/
private theorem block_bound (d e f r k : Nat) (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k)
    (hr : r < 2*(d+e+f)) :
    total (blocks d e f)
      (fun t => incidence r t.1 + incidence r t.2.1 + incidence r t.2.2) ≤
      k^2 * multiplicity r := by
  rw [total_add, total_add, blocks, first _ _ (incidence r),
    second _ _ (fun t : Nat × Nat => incidence r t.1),
    second _ _ (fun t : Nat × Nat => incidence r t.2),
    first _ _ (incidence r), second _ _ (incidence r),
    pairs_length, List.length_map, List.length_map, List.length_range,
    List.length_range, List.length_range, incidence_zero, incidence_shift, incidence_shift]
  rw [Nat.pow_two]
  by_cases h₁ : r/2 < d
  · rw [ite_eq_left h₁, ite_eq_right (by omega : ¬ (d ≤ r/2 ∧ r/2 < d+e)),
      ite_eq_right (by omega : ¬ (d+e ≤ r/2 ∧ r/2 < d+e+f))]
    simp only [Nat.mul_zero, Nat.add_zero]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul he hf)
  · rw [ite_eq_right h₁]
    by_cases h₂ : r/2 < d+e
    · rw [ite_eq_left (by omega : d ≤ r/2 ∧ r/2 < d+e),
        ite_eq_right (by omega : ¬ (d+e ≤ r/2 ∧ r/2 < d+e+f))]
      simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hf)
    · rw [ite_eq_right (by omega : ¬ (d ≤ r/2 ∧ r/2 < d+e)),
        ite_eq_left (by omega : d+e ≤ r/2 ∧ r/2 < d+e+f)]
      simp only [Nat.mul_zero, Nat.zero_add, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hd he)

theorem row_types (d e f k : Nat) (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k)
    (r : Fin (2*(d+e+f))) :
    rowSum (system d e f) r ≤ if r.val%2 = 0 then 8*k^2 else 4*k^2+1 := by
  have hs := slack_sum _ _ r r.isLt
  have hb := block_bound d e f r.val k hd he hf r.isLt
  have h1 := total_le (blocks d e f) _ _ (pattern_bound r)
  have hc := Nat.le_trans h1 hb
  unfold rowSum at hs ⊢
  rw [system, List.map_append, List.sum_append, hs, List.map_map]
  have ht : total (pairs (blocks d e f) patterns) (fun x =>
      (cell (2*(d+e+f)) x.1 x.2).coeff r) ≤ k^2 * multiplicity r := by
    rw [total_pairs]
    exact hc
  unfold total multiplicity at ht
  simp only [Function.comp_def]
  split <;> rename_i hp
  · rw [ite_eq_left hp, Nat.mul_comm (k^2) 8] at ht
    exact ht
  · rw [ite_eq_right hp, Nat.mul_comm (k^2) 4] at ht
    exact Nat.add_le_add_right ht 1

/-- The row sum bound D from Section 4.1 for any three ranks at most k. -/
theorem paired_row_bound (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k) (he : e ≤ k)
    (hf : f ≤ k) (r : Fin (2*(d+e+f))) :
    rowSum (system d e f) r ≤ 8*k^2 := by
  have hs : 0 < k^2 := Nat.pow_pos hk
  apply Nat.le_trans (row_types d e f k hd he hf r)
  split <;> omega

/-! ## Instantiating the indexed matrix product -/

theorem width_pos {k : Nat} (hk : 0 < k) : 0 < 8*k^2 :=
  Nat.mul_pos (by decide) (Nat.pow_pos hk)

/-- One matrix product for a permuted triple, including the leg phase. -/
def matrixTerm (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Int :=
  let m := 2*(a.length+b.length+c.length)
  let z : Fin ((8*k^2)^m) := ⟨0, Nat.pow_pos (width_pos hk)⟩
  phase a b c * Products.balanced
    (Products.matrices (Products.box (8*k^2) m) (system a.length b.length c.length)
       (rhs a b c) (n.log2+1)) z z

theorem matrixTerm_correct (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) (hn : n ≠ 0) (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    matrixTerm k hk a b c n = contribution a b c n := by
  have hl : n < 2^(n.log2+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have h := fun i => Nat.lt_of_le_of_lt (rhs_le a b c n ha hb hc i) hl
  unfold matrixTerm
  rw [contribution_correct a b c n hn ha hb hc]
  exact congrArg (fun t => phase a b c * t)
    (Products.box_exact _ (width_pos hk) _ (paired_row_bound _ _ _ k hk hd he hf) _ _ h)

theorem plan_rank {a : Axis} {p : Nat × Axis} (hp : p ∈ plans a) :
    p.2.length = a.length := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  simp only [List.length_zip, (ordered hu).length_eq, List.length_map, Nat.min_self]

private theorem in_pairs {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ pairs xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hy⟩

/-- The sum of finite, balanced products agrees with the signed formula for
every triple of size n whose ranks are at most k. -/
theorem matrix_sum_correct (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) (hn : n ≠ 0) (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    sumPlans a b c (fun x y z => matrixTerm k hk x y z n) = signedFormula a b c n := by
  unfold signedFormula sumPlans
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hx,hyz⟩ := in_pairs hp
  obtain ⟨hy,hz⟩ := in_pairs hyz
  dsimp only
  rw [matrixTerm_correct k hk _ _ _ (Nat.le_trans (Nat.le_of_eq (plan_rank hx)) hd)
    (Nat.le_trans (Nat.le_of_eq (plan_rank hy)) he) (Nat.le_trans (Nat.le_of_eq (plan_rank hz)) hf)
    n hn ((plan_size hx).trans ha) ((plan_size hy).trans hb) ((plan_size hz).trans hc)]

/-! ## Counting states and permutations -/

theorem state_count (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k) (he : e ≤ k)
    (hf : f ≤ k) :
    (8*k^2)^(2*(d+e+f)) ≤ (16*k^2)^(6*k) := by
  exact Nat.le_trans (Nat.pow_le_pow_right (width_pos hk) (by omega : 2*(d+e+f) ≤ 6*k))
    (Nat.pow_le_pow_left (by omega) _)

theorem temporary_state_count (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k) (he : e ≤ k)
    (hf : f ≤ k) :
    (2*(8*k^2))^(2*(d+e+f)) ≤ (16*k^2)^(6*k) := by
  rw [← Nat.mul_assoc]
  exact Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos hk)) (by omega)

private theorem fact_le {n k : Nat} (h : n ≤ k) : fact n ≤ k^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [fact, Nat.pow_succ']
    exact Nat.mul_le_mul h (ih (by omega))

theorem factorial_bound (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k) (he : e ≤ k)
    (hf : f ≤ k) : fact d * fact e * fact f ≤ k^(3*k) := by
  apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul (fact_le hd) (fact_le he)) (fact_le hf))
  rw [← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right hk (by omega)

/-- Explicit version of the rank factor with any fixed multiple s of k in
the exponent. Taking s = 6 covers a temporary table, and s = 18 covers
the cube of the matrix order. The factor for permutations is included. -/
theorem rank_factor (d e f k s : Nat) (hk : 0 < k) (hd : d ≤ k) (he : e ≤ k)
    (hf : f ≤ k) :
    fact d * fact e * fact f * (16*k^2)^(s*k) ≤
      2^(4*s*k + (k.log2+1)*((2*s+3)*k)) := by
  have hl : k ≤ 2^(k.log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hk)).mp (Nat.lt_succ_self _))
  apply Nat.le_trans (Nat.mul_le_mul_right _ (factorial_bound d e f k hk hd he hf))
  rw [Nat.mul_pow, Nat.mul_left_comm (k^(3*k)), ← Nat.pow_mul, ← Nat.pow_add,
    Nat.pow_add 2, Nat.mul_assoc 4, Nat.pow_mul 2 4, Nat.pow_mul 2 (k.log2+1)]
  have h : 3*k + 2*(s*k) = (2*s+3)*k := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_comm]
  rw [h]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl _)

theorem column_count (d e f k : Nat) (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) :
    (system d e f).length ≤ 8*k^3+3*k := by
  have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hd) he) hf
  rw [system_length, show k^3 = k*k*k by rw [Nat.pow_succ, Nat.pow_two],
    ← Nat.mul_assoc, ← Nat.mul_assoc]
  omega

/-- Total temporary state count across all permutation triples. -/
theorem temporary_rank_factor (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k)
    (he : e ≤ k) (hf : f ≤ k) :
    fact d * fact e * fact f * (2*(8*k^2))^(2*(d+e+f)) ≤
      2^(24*k + (k.log2+1)*(15*k)) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (temporary_state_count d e f k hk hd he hf))
    (rank_factor d e f k 6 hk hd he hf)

/-- Number of scalar products of entries in ordinary matrix multiplication
at the stated order, across all permutation triples. -/
theorem cubic_rank_factor (d e f k : Nat) (hk : 0 < k) (hd : d ≤ k)
    (he : e ≤ k) (hf : f ≤ k) :
    fact d * fact e * fact f * ((8*k^2)^(2*(d+e+f)))^3 ≤
      2^(72*k + (k.log2+1)*(39*k)) := by
  have h := Nat.pow_le_pow_left (state_count d e f k hk hd he hf) 3
  rw [← Nat.pow_mul (16*k^2), show 6*k*3 = 18*k by omega] at h
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) (rank_factor d e f k 18 hk hd he hf)

end HookLean.StateBound
