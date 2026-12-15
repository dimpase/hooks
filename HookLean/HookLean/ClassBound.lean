import HookLean.Factorial
import HookLean.Grid

/-!
# Integer arithmetic in the character sum

For cycle types of the symmetric group the weight of a type is its
conjugacy class size. All the terms then have the same denominator,
the group order. We bound signed partial sums with the triangle
inequality before dividing. The only character estimate needed here is
the coarse bound by the group order.

The class formula and the representation-theoretic character estimate
enter as explicit hypotheses. The magnitude bounds do not use
divisibility of the final numerator.
-/

namespace HookLean.ClassBound

variable {α : Type}

/-- The number of magnitude bits of a natural number, with zero using no bits. -/
def bits (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

theorem lt_two_pow_bits (n : Nat) : n < 2 ^ bits n := by
  by_cases h : n = 0
  · simp [h, bits]
  · exact (Nat.log2_lt h).mp (by simp [bits, h])

theorem bits_le_of_lt {n m : Nat} (h : n < 2 ^ m) : bits n ≤ m := by
  by_cases hz : n = 0
  · simp [bits, hz]
  · simp only [bits, hz, ↓reduceIte]
    exact (Nat.log2_lt hz).mpr h

theorem fact_le_self_pow (n : Nat) : fact n ≤ n ^ n := by
  induction n with
  | zero => simp [fact]
  | succ n ih =>
    rw [fact, Nat.pow_succ, Nat.mul_comm (n+1) (fact n)]
    exact Nat.mul_le_mul_right _ (Nat.le_trans ih (Nat.pow_le_pow_left (Nat.le_succ n) n))

/-- A strict bound for positive sizes. For the empty partition, zero factorial is one. -/
theorem fact_lt_pow_bits {n : Nat} (hn : 0 < n) : fact n < 2 ^ (bits n * n) := by
  rw [Nat.pow_mul]
  exact Nat.lt_of_le_of_lt (fact_le_self_pow n)
    (Nat.pow_lt_pow_left (lt_two_pow_bits n) (Nat.ne_of_gt hn))

/-- The multiples of i among 1 through ia contribute i^a a! to (ia)!. -/
theorem cycleBlock_dvd {i : Nat} (hi : 0 < i) (a : Nat) :
    i ^ a * fact a ∣ fact (i * a) := by
  induction a with
  | zero => simp [fact]
  | succ a ih =>
    have h : i * a ≤ i * (a+1) - 1 := by rw [Nat.mul_succ]; omega
    have hpos : 0 < i * (a+1) := Nat.mul_pos hi (Nat.succ_pos _)
    have heq : fact (i * (a+1)) = i * (a+1) * fact (i * (a+1) - 1) := by
      have hrec := fact.eq_2 (i * (a+1) - 1)
      change fact (i * (a+1) - 1 + 1) = _ at hrec
      rwa [Nat.sub_add_cancel hpos] at hrec
    have hprod : i ^ (a+1) * fact (a+1) = i * (a+1) * (i ^ a * fact a) := by
      rw [Nat.pow_succ, fact.eq_2]
      grind
    rw [heq, hprod]
    exact Nat.mul_dvd_mul_left _ (Nat.dvd_trans ih (fact_dvd_fact h))

/-- Product of the centralizer factors for a list of cycle lengths and multiplicities. -/
def centralizer : List Nat → List Nat → Nat
  | i :: is, a :: as => (i ^ a * fact a) * centralizer is as
  | _, _ => 1

theorem centralizer_dvd {ws as : List Nat} (hp : ∀ w ∈ ws, 0 < w)
    (hl : as.length = ws.length) : centralizer ws as ∣ fact (wt ws as) := by
  induction as generalizing ws with
  | nil => cases ws <;> simp [centralizer]
  | cons a as ih =>
    cases ws with
    | nil => simp at hl
    | cons i is =>
      have tail := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) (by simpa using hl)
      exact Nat.dvd_trans
        (Nat.mul_dvd_mul (cycleBlock_dvd (hp i (by simp)) a) tail)
        (fact_mul_fact_dvd (i * a) (wt is as))

/-- Centralizer order for a cycle type listed by multiplicities from length 1. -/
def z (a : List Nat) : Nat := centralizer (weights a.length) a

/-- Orbit size computed by exact division for every valid cycle type. -/
def classSize (n : Nat) (a : List Nat) : Nat := fact n / z a

theorem z_dvd_fact {n : Nat} {a : List Nat}
    (hl : a.length = n) (hw : wt (weights n) a = n) : z a ∣ fact n := by
  unfold z
  rw [hl]
  have hd := centralizer_dvd (as := a) (weights_pos n) (by simpa using hl)
  rwa [hw] at hd

theorem classSize_mul_z {n : Nat} {a : List Nat}
    (hl : a.length = n) (hw : wt (weights n) a = n) :
    classSize n a * z a = fact n :=
  Nat.div_mul_cancel (z_dvd_fact hl hw)

theorem classSize_le (n : Nat) (a : List Nat) : classSize n a ≤ fact n :=
  Nat.div_le_self _ _

/-- Class sizes multiply the three characters before any division. -/
def numerator (classes : List α) (size : α → Nat) (X Y Z : α → Int) : Int :=
  (classes.map (fun a => (size a : Int) * X a * Y a * Z a)).sum

/-- Evaluate the class formula by one integer division after the sum. -/
def coefficient (n : Nat) (classes : List α) (size : α → Nat) (X Y Z : α → Int) : Int :=
  numerator classes size X Y Z / (fact n : Int)

variable {n : Nat} {classes : List α} {size : α → Nat} {X Y Z : α → Int}

theorem coefficient_congr {X' Y' Z' : α → Int}
    (hX : ∀ a ∈ classes, X a = X' a)
    (hY : ∀ a ∈ classes, Y a = Y' a)
    (hZ : ∀ a ∈ classes, Z a = Z' a) :
    coefficient n classes size X Y Z = coefficient n classes size X' Y' Z' := by
  unfold coefficient numerator
  have h : classes.map (fun a => (size a : Int) * X a * Y a * Z a) =
      classes.map (fun a => (size a : Int) * X' a * Y' a * Z' a) := by
    apply List.map_congr_left
    intro a ha
    rw [hX a ha, hY a ha, hZ a ha]
  rw [h]

/-- The division gives exactly the integer specified by the class identity. -/
theorem coefficient_eq {g : Int}
    (h : numerator classes size X Y Z = (fact n : Int) * g) :
    coefficient n classes size X Y Z = g := by
  unfold coefficient
  rw [h]
  exact Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (fact_pos n)))

theorem remainder_zero {g : Int}
    (h : numerator classes size X Y Z = (fact n : Int) * g) :
    numerator classes size X Y Z % (fact n : Int) = 0 := by
  rw [h]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_mul_right _ _)

/-- Every sum of rows bounded by M is controlled by the combined class size. -/
theorem numerator_le {M : Nat}
    (hX : ∀ a ∈ classes, (X a).natAbs ≤ M)
    (hY : ∀ a ∈ classes, (Y a).natAbs ≤ M)
    (hZ : ∀ a ∈ classes, (Z a).natAbs ≤ M) :
    (numerator classes size X Y Z).natAbs ≤ (classes.map size).sum * M ^ 3 := by
  induction classes with
  | nil => simp [numerator]
  | cons a as ih =>
    have ht := ih (fun b hb => hX b (List.mem_cons_of_mem a hb))
      (fun b hb => hY b (List.mem_cons_of_mem a hb))
      (fun b hb => hZ b (List.mem_cons_of_mem a hb))
    have ha : a ∈ a :: as := List.mem_cons_self
    have hterm : ((size a : Int) * X a * Y a * Z a).natAbs ≤ size a * M ^ 3 := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast]
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one, ← Nat.mul_assoc, ← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.le_refl _) (hX a ha)) (hY a ha)) (hZ a ha)
    simp only [numerator, List.map_cons, List.sum_cons, Nat.add_mul]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hterm ht)

/-- Dropping any classes cannot increase the sum of their sizes. -/
theorem mass_le_of_sublist {l : List α} (h : l.Sublist classes) (w : α → Nat) :
    (l.map w).sum ≤ (classes.map w).sum := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons a _ ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left ih _

/-- Bound any selected sublist, including one term, a prefix, or the whole sum. -/
theorem sublist_le_fourth {l : List α}
    (h : l.Sublist classes) (hw : (classes.map size).sum = fact n)
    (hX : ∀ a ∈ classes, (X a).natAbs ≤ fact n)
    (hY : ∀ a ∈ classes, (Y a).natAbs ≤ fact n)
    (hZ : ∀ a ∈ classes, (Z a).natAbs ≤ fact n) :
    (numerator l size X Y Z).natAbs ≤ (fact n) ^ 4 := by
  have hm : (l.map size).sum ≤ fact n := hw ▸ mass_le_of_sublist h size
  have hs := numerator_le (size := size)
    (fun b hb => hX b (h.subset hb)) (fun b hb => hY b (h.subset hb))
    (fun b hb => hZ b (h.subset hb))
  rw [Nat.pow_succ, Nat.mul_comm _ (fact n)]
  exact Nat.le_trans hs (Nat.mul_le_mul_right _ hm)

private theorem fourth_lt_two_pow (hn : 0 < n) :
    (fact n) ^ 4 < 2 ^ (4 * n * bits n) := by
  have he : 4 * n * bits n = bits n * n * 4 := by grind
  rw [he, Nat.pow_mul]
  exact Nat.pow_lt_pow_left (fact_lt_pow_bits hn) (by decide)

/-- At most 4 n bits(n) magnitude bits suffice for every partial sum.
One additional bit suffices for the sign in a sign-magnitude encoding. -/
theorem prefix_bits (j : Nat) (hn : 0 < n) (hw : (classes.map size).sum = fact n)
    (hX : ∀ a ∈ classes, (X a).natAbs ≤ fact n)
    (hY : ∀ a ∈ classes, (Y a).natAbs ≤ fact n)
    (hZ : ∀ a ∈ classes, (Z a).natAbs ≤ fact n) :
    bits (numerator (classes.take j) size X Y Z).natAbs ≤ 4 * n * bits n := by
  have hs := sublist_le_fourth (List.take_sublist j classes) hw hX hY hZ
  apply bits_le_of_lt
  apply Nat.lt_of_le_of_lt hs
  exact fourth_lt_two_pow hn

/-- A square bound suffices for every character estimate in this file. -/
theorem le_of_square_le {x N : Nat} (h : x ^ 2 ≤ N) : x ≤ N :=
  Nat.le_trans (Nat.le_pow (by decide)) h

/-- Any product of at most four factors bounded by the group order fits in
the same magnitude bound as a summand. This also covers intermediate
products before the last character value is included. -/
theorem product_bits (hn : 0 < n) (xs : List Int)
    (hlen : xs.length ≤ 4) (h : ∀ x ∈ xs, x.natAbs ≤ fact n) :
    bits xs.prod.natAbs ≤ 4 * n * bits n := by
  have aux (ys : List Int) (hy : ∀ y ∈ ys, y.natAbs ≤ fact n) :
      ys.prod.natAbs ≤ fact n ^ ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.prod_cons, List.length_cons, Int.natAbs_mul, Nat.pow_succ, Nat.mul_comm _ (fact n)]
      exact Nat.mul_le_mul (hy y (by simp)) (ih (fun z hz => hy z (List.mem_cons_of_mem y hz)))
  apply bits_le_of_lt
  apply Nat.lt_of_le_of_lt (Nat.le_trans (aux xs h) (Nat.pow_le_pow_right (fact_pos n) hlen))
  exact fourth_lt_two_pow hn

private theorem mass_le_length_mul {M : Nat} (l : List α) (w : α → Nat)
    (h : ∀ a ∈ l, w a ≤ M) : (l.map w).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    rw [Nat.add_comm _ M]
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (List.mem_cons_of_mem a hb)))

/-- A coarse estimate on the number of grid points, sufficient for bit lengths. -/
theorem box_le_pow (ws : List Nat) (m : Nat) :
    (Grid.box ws m).length ≤ (m+1)^ws.length := by
  induction ws with
  | nil => simp [Grid.box]
  | cons w ws ih =>
    rw [Grid.box, List.length_flatMap, List.length_cons, Nat.pow_succ]
    apply Nat.le_trans _ (Nat.mul_le_mul_right (m+1) ih)
    apply mass_le_length_mul
    intro a _
    simp only [List.length_map, List.length_range]
    exact Nat.succ_le_succ (Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _))

/-- A concrete estimate without an assumption about the sum of class sizes.
Bounding the number of terms separately costs one extra block of n bits(n)
magnitude bits. The rows need only satisfy the specified absolute bounds. -/
theorem grid_prefix_bits {X Y Z : List Nat → Int} (j : Nat) (hn : 0 < n)
    (hX : ∀ a ∈ Grid.layer n n, (X a).natAbs ≤ fact n)
    (hY : ∀ a ∈ Grid.layer n n, (Y a).natAbs ≤ fact n)
    (hZ : ∀ a ∈ Grid.layer n n, (Z a).natAbs ≤ fact n) :
    bits (numerator ((Grid.layer n n).take j) (classSize n) X Y Z).natAbs ≤
      5 * n * bits n := by
  let l := (Grid.layer n n).take j
  have hlen : l.length ≤ (n+1)^n := by
    have hbox := box_le_pow (weights n) n
    rw [weights_length] at hbox
    apply Nat.le_trans _ hbox
    apply Nat.le_trans _ (List.length_filter_le (fun a => wt (weights n) a == n) (Grid.points n))
    exact (List.take_sublist j (Grid.layer n n)).length_le
  have hm : (l.map (classSize n)).sum ≤ (n+1)^n * fact n :=
    Nat.le_trans (mass_le_length_mul l (classSize n) (fun a _ => classSize_le n a))
      (Nat.mul_le_mul_right _ hlen)
  have hs := numerator_le (classes := l) (size := classSize n)
    (fun a ha => hX a (List.mem_of_mem_take ha))
    (fun a ha => hY a (List.mem_of_mem_take ha))
    (fun a ha => hZ a (List.mem_of_mem_take ha))
  apply bits_le_of_lt
  apply Nat.lt_of_le_of_lt (Nat.le_trans hs (Nat.mul_le_mul_right _ hm))
  rw [Nat.mul_assoc, Nat.mul_comm (fact n) (fact n ^ 3), ← Nat.pow_succ]
  have hc : (n+1)^n ≤ 2 ^ (bits n * n) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (lt_two_pow_bits n) _
  have hf := Nat.pow_lt_pow_left (fact_lt_pow_bits hn) (show 4 ≠ 0 by decide)
  have he : 5 * n * bits n = bits n * n + bits n * n * 4 := by grind
  rw [he, Nat.pow_add, Nat.pow_mul 2 (bits n * n) 4]
  exact Nat.mul_lt_mul_of_le_of_lt hc hf (Nat.pow_pos (by decide))

end HookLean.ClassBound
