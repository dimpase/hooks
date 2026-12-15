import Std

/-!
# Signed binary counts for a system of nonnegative linear equations

For an arbitrary finite list of columns, compare the carry calculation with an
independent enumeration of bit assignments.  A marked column admits only its
lowest bit, with weight -1 for the choice 1.  The table recurrence never forms
the exponential list used by the specification.

The vectors are indexed by equations.  Repeated columns are distinct choices.
We work over natural-number coordinates, so subtraction needs a guard.
-/
namespace HookLean.Carry

abbrev Vec (m : Nat) := Fin m → Nat
abbrev Table (m : Nat) := Vec m → Int

structure Column (m : Nat) where
  coeff : Vec m
  marked : Bool

variable {m : Nat}

def Column.sign (v : Column m) : Int := if v.marked then -1 else 1

def active (A : List (Column m)) (j : Nat) :=
  A.filter fun v => j == 0 || !v.marked

def zero : Vec m := fun _ => 0

def start : Table m := fun c => if ∀ i, c i = 0 then 1 else 0

/-- The two choices of one bit, with displacement scaled by q. -/
def update (q : Nat) (v : Column m) (W : Table m) : Table m := fun w =>
  W w + if ∀ i, q * v.coeff i ≤ w i then
    v.sign * W (fun i => w i - q * v.coeff i)
  else 0

/-- Process columns from right to left, in any fixed order. -/
def scan (q : Nat) (vs : List (Column m)) (W : Table m) : Table m :=
  vs.foldr (update q) W

def digit (b j : Nat) := b / 2^j % 2

def pick (b : Vec m) (j : Nat) (c : Vec m) : Vec m :=
  fun i => digit (b i) j + 2 * c i

/-- Equations (4.3) and (4.4). The argument c is the outgoing carry. -/
def table (A : List (Column m)) (b : Vec m) : Nat → Table m
  | 0 => start
  | j+1 => fun c => scan 1 (active A j) (table A b j) (pick b j c)

/-! ## An independent exhaustive specification -/

abbrev Item (m : Nat) := Vec m × Int

/-- An item stores the full vector of totals and the weight of one assignment. -/
def select (q : Nat) (v : Column m) (x : Item m) : Item m :=
  (fun i => x.1 i + q * v.coeff i, v.sign * x.2)

def branch (q : Nat) (v : Column m) (xs : List (Item m)) : List (Item m) :=
  xs ++ xs.map (select q v)

/-- Each ordinary variable has j bits. Each marked one has just the lowest
bit when j is positive. The entries of the list retain all repetitions. -/
def assignments (A : List (Column m)) : Nat → List (Item m)
  | 0 => [(zero, 1)]
  | j+1 => (active A j).foldr (branch (2^j)) (assignments A j)

def atTotal (w : Vec m) (x : Item m) : Int :=
  if ∀ i, x.1 i = w i then x.2 else 0

def histogram (xs : List (Item m)) : Table m := fun w => (xs.map (atTotal w)).sum

private theorem select_hit (q : Nat) (v : Column m) (w : Vec m)
    (h : ∀ i, q * v.coeff i ≤ w i) (x : Item m) :
    atTotal w (select q v x) =
    v.sign * atTotal (fun i => w i - q * v.coeff i) x := by
  have iff : (∀ i, x.1 i + q * v.coeff i = w i) ↔
      (∀ i, x.1 i = w i - q * v.coeff i) := by
    constructor <;> intro he i <;> specialize he i <;> specialize h i <;> omega
  simp only [atTotal, select, iff]
  split <;> simp

private theorem select_miss (q : Nat) (v : Column m) (w : Vec m)
    (h : ¬ ∀ i, q * v.coeff i ≤ w i) (x : Item m) :
    atTotal w (select q v x) = 0 := by
  simp only [atTotal, select]
  apply ite_eq_right
  intro he
  apply h
  intro i
  specialize he i
  omega

theorem histogram_branch (q : Nat) (v : Column m) (xs : List (Item m)) :
    histogram (branch q v xs) = update q v (histogram xs) := by
  funext w
  simp only [histogram, branch, List.map_append, List.sum_append, update]
  congr 1
  split
  next h =>
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, select_hit q v w h, Int.mul_add]
  next h =>
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, select_miss q v w h, Int.add_zero]

private theorem histogram_scan (q : Nat) (vs : List (Column m)) (xs : List (Item m)) :
    histogram (vs.foldr (branch q) xs) = scan q vs (histogram xs) := by
  unfold scan
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.foldr_cons, histogram_branch, ih]

theorem histogram_succ (A : List (Column m)) (j : Nat) :
    histogram (assignments A (j+1)) = scan (2^j) (active A j) (histogram (assignments A j)) :=
  histogram_scan ..

/-! ## The carry invariant -/

def offset (b : Vec m) (j : Nat) (c : Vec m) : Vec m :=
  fun i => b i % 2^j + 2^j * c i

theorem residue_succ (b j : Nat) :
    b % 2^(j+1) = b % 2^j + 2^j * digit b j := by
  rw [Nat.pow_succ, Nat.mod_mul]; rfl

theorem offset_succ (b c : Vec m) (j : Nat) :
    offset b (j+1) c = offset b j (pick b j c) := by
  funext i
  unfold offset pick
  rw [residue_succ, Nat.pow_succ, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc]

/-- Scalar form of (4.2), in both directions. -/
theorem step_iff (b j c d y : Nat) :
    b % 2^j + 2^j * c + 2^j * y = b % 2^(j+1) + 2^(j+1) * d ↔
    c + y = digit b j + 2 * d := by
  rw [residue_succ, Nat.pow_succ, Nat.add_assoc, Nat.add_assoc, ← Nat.mul_add,
    Nat.mul_assoc, ← Nat.mul_add, Nat.add_left_cancel_iff]
  exact ⟨Nat.mul_left_cancel (Nat.two_pow_pos j), congrArg (2^j * ·)⟩

private theorem offset_guard (j b a c : Nat) :
    2^j * a ≤ b % 2^j + 2^j * c ↔ a ≤ c := by
  constructor
  · intro h
    by_cases hc : a ≤ c
    · exact hc
    have ht := Nat.mul_le_mul_left (2^j) (show c + 1 ≤ a by omega)
    rw [Nat.mul_add, Nat.mul_one] at ht
    have hr := Nat.mod_lt b (Nat.two_pow_pos j)
    omega
  · intro h
    exact Nat.le_trans (Nat.mul_le_mul_left _ h) (Nat.le_add_left ..)

private theorem scan_offset (b : Vec m) (j : Nat) (W : Table m) (vs : List (Column m)) :
    scan 1 vs (fun c => W (offset b j c)) =
    (fun c => scan (2^j) vs W (offset b j c)) := by
  unfold scan
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    funext w
    simp only [List.foldr_cons, ih, update, Nat.one_mul]
    have he : (∀ i, 2^j * v.coeff i ≤ offset b j w i) ↔ ∀ i, v.coeff i ≤ w i :=
      forall_congr' fun i => offset_guard j (b i) (v.coeff i) (w i)
    simp only [he]
    split
    next h =>
      have heq : offset b j (fun i => w i - v.coeff i) =
          fun i => offset b j w i - 2^j * v.coeff i := by
        funext i
        simp only [offset, Nat.mul_sub, Nat.add_sub_assoc (Nat.mul_le_mul_left (2^j) (h i))]
      rw [heq]
    next => rfl

/-- The table at depth j counts exactly the assignments in (4.1), with signs. -/
theorem invariant (A : List (Column m)) (b : Vec m) (j : Nat) :
    table A b j = fun c => histogram (assignments A j) (offset b j c) := by
  induction j with
  | zero =>
    funext c
    simp [table, start, histogram, assignments, atTotal, zero, offset, Nat.mod_one, eq_comm]
  | succ j ih =>
    funext c
    rw [table, ih, scan_offset, histogram_succ, offset_succ]

/-- At zero outgoing carry all equations are exact if the targets fit in j bits. -/
theorem exact_count (A : List (Column m)) (b : Vec m) (j : Nat)
    (h : ∀ i, b i < 2^j) :
    table A b j zero = histogram (assignments A j) b := by
  rw [invariant]
  have hz : offset b j zero = b := by
    funext i
    simp only [offset, zero, Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt (h i)]
  exact congrArg (histogram (assignments A j)) hz

/-- Equal low digits imply exactly the same table, before restoring outer signs. -/
theorem shared_prefix (A : List (Column m)) (b b' : Vec m) (j : Nat)
    (h : ∀ i, b i % 2^j = b' i % 2^j) :
    table A b j = table A b' j := by
  rw [invariant, invariant]
  funext c
  have he : offset b j c = offset b' j c := by
    funext i
    simp only [offset, h i]
  exact congrArg (histogram (assignments A j)) he

/-! ## Support bounds and coefficient growth -/

def rowSum (vs : List (Column m)) (i : Fin m) : Nat :=
  (vs.map (fun v => v.coeff i)).sum

theorem rowSum_active_le (A : List (Column m)) (j : Nat) (i : Fin m) :
    rowSum (active A j) i ≤ rowSum A i := by
  unfold rowSum active
  induction A with
  | nil => simp
  | cons v vs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

private theorem scan_support (W : Table m) (i : Fin m) (D : Nat)
    (hw : ∀ w, W w ≠ 0 → w i < D) (vs : List (Column m)) :
    ∀ w, scan 1 vs W w ≠ 0 → w i < D + rowSum vs i := by
  induction vs with
  | nil => simpa [scan, rowSum] using hw
  | cons v vs ih =>
    intro w h
    simp only [rowSum, List.map_cons, List.sum_cons]
    unfold rowSum at ih
    by_cases h1 : scan 1 vs W w = 0
    · change update 1 v (scan 1 vs W) w ≠ 0 at h
      simp only [update, h1, Nat.one_mul, Int.zero_add] at h
      split at h
      next hle =>
        have h2 : scan 1 vs W (fun k => w k - v.coeff k) ≠ 0 := by
          intro hz
          exact h (by rw [hz, Int.mul_zero])
        have hl := ih _ h2
        specialize hle i
        change w i - v.coeff i < _ at hl
        omega
      next => contradiction
    · specialize ih w h1
      omega

/-- Nonzero carries occupy the box with side D. This holds for each row
separately and requires no positivity of weights. -/
theorem carry_bound (A : List (Column m)) (b : Vec m) (D : Nat) (hd : 0 < D)
    (i : Fin m) (hr : rowSum A i ≤ D) (j : Nat) :
    ∀ c, table A b j c ≠ 0 → c i < D := by
  induction j with
  | zero =>
    intro c h
    simp only [table, start] at h
    split at h
    next he => rw [he i]; exact hd
    next => contradiction
  | succ j ih =>
    intro c h
    have h1 := scan_support _ i D ih (active A j) (pick b j c) h
    have h2 := rowSum_active_le A j i
    unfold pick at h1
    omega

/-- A partial scan with row sum at most D needs coordinates below 2D. -/
theorem temporary_bound (A vs : List (Column m)) (b : Vec m) (D : Nat)
    (hd : 0 < D) (i : Fin m) (hr : rowSum A i ≤ D) (hs : rowSum vs i ≤ D)
    (j : Nat) (w : Vec m) (h : scan 1 vs (table A b j) w ≠ 0) :
    w i < 2 * D := by
  have ht := scan_support _ i D (carry_bound A b D hd i hr j) vs w h
  omega

theorem scan_abs_bound (W : Table m) (B : Nat) (hw : ∀ w, (W w).natAbs ≤ B)
    (vs : List (Column m)) (w : Vec m) :
    (scan 1 vs W w).natAbs ≤ B * 2^vs.length := by
  induction vs generalizing w with
  | nil => simpa [scan] using hw w
  | cons v vs ih =>
    change (update 1 v (scan 1 vs W) w).natAbs ≤ B * 2^(vs.length + 1)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    apply Nat.add_le_add (ih w)
    split
    next =>
      have hs : v.sign.natAbs = 1 := by
        unfold Column.sign
        split <;> rfl
      rw [Int.natAbs_mul, hs, Nat.one_mul]
      exact ih _
    next => exact Nat.zero_le _

/-- At depth j the absolute value of any integer count is at most 2^(Nj). -/
theorem count_bound (A : List (Column m)) (b : Vec m) (j : Nat) :
    ∀ c, (table A b j c).natAbs ≤ 2^(A.length * j) := by
  induction j with
  | zero =>
    intro c
    simp only [table, start, Nat.mul_zero, Nat.pow_zero]
    split <;> decide
  | succ j ih =>
    intro c
    rw [table, Nat.mul_succ, Nat.pow_add]
    apply Nat.le_trans (scan_abs_bound _ _ ih _ _)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ A))

/-- A temporary table in digit j has one more digit's worth of choices. -/
theorem temporary_count_bound (A vs : List (Column m)) (b : Vec m)
    (h : vs.length ≤ A.length) (j : Nat) (w : Vec m) :
    (scan 1 vs (table A b j) w).natAbs ≤ 2^(A.length * (j+1)) := by
  rw [Nat.mul_succ, Nat.pow_add]
  exact Nat.le_trans (scan_abs_bound _ _ (count_bound A b j) _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h))

/-! ## Simultaneous right-hand sides (Section 4.3) -/

/-- For the hook application, r indexes the equation whose target is the leg. -/
def leg (b : Vec m) (r : Fin m) (a : Nat) : Vec m :=
  fun i => if i = r then a else b i

theorem hook_sharing (A : List (Column m)) (b : Vec m) (r : Fin m) (j a : Nat) :
    table A (leg b r (2^j+a)) j = table A (leg b r a) j := by
  apply shared_prefix
  intro i
  unfold leg
  split
  next => exact Nat.add_mod_left ..
  next => rfl

abbrev Node (m : Nat) := Nat × Table m

/-- The two child lists consume the same list of scanned parent tables.
Their concatenation orders legs by the integer value of their low digits. -/
def nodes (A : List (Column m)) (b : Vec m) (r : Fin m) : Nat → List (Node m)
  | 0 => [(0, start)]
  | j+1 =>
    let parents := (nodes A b r j).map fun x =>
      (x.1, scan 1 (active A j) x.2)
    let children (t : Nat) := parents.map fun x =>
      (t + x.1, fun c => x.2 (pick (leg b r (t + x.1)) j c))
    children 0 ++ children (2^j)

theorem nodes_correct (A : List (Column m)) (b : Vec m) (r : Fin m) (j : Nat) :
    nodes A b r j = (List.range (2^j)).map (fun a => (a, table A (leg b r a) j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [nodes, ih, Nat.pow_succ, Nat.mul_two, List.range_add, List.map_append]
    simp only [List.map_map, Function.comp_def, Nat.zero_add]
    congr 1
    · apply List.map_congr_left
      intro a _
      simp only [table, hook_sharing]

def allLegs (A : List (Column m)) (b : Vec m) (r : Fin m) (j n : Nat) : List Int :=
  ((nodes A b r j).take n).map (fun x => x.2 zero)

/-- The simultaneous list computes the signed counts for every leg in order,
for one system and before multiplication by the external signs in (3.5). -/
theorem allLegs_correct (A : List (Column m)) (b : Vec m) (r : Fin m) (j n : Nat)
    (hb : ∀ i, b i < 2^j) (hn : n ≤ 2^j) :
    allLegs A b r j n =
      (List.range n).map (fun a => histogram (assignments A j) (leg b r a)) := by
  unfold allLegs
  rw [nodes_correct, ← List.map_take, List.take_range, Nat.min_eq_left hn, List.map_map]
  apply List.map_congr_left
  intro a ha
  apply exact_count
  intro i
  unfold leg
  split
  next => exact Nat.lt_of_lt_of_le (List.mem_range.mp ha) hn
  next => exact hb i

/-- Number of parent tables scanned by the list construction. -/
def parentCount (A : List (Column m)) (b : Vec m) (r : Fin m) : Nat → Nat
  | 0 => 0
  | j+1 => parentCount A b r j + (nodes A b r j).length

theorem parentCount_exact (A : List (Column m)) (b : Vec m) (r : Fin m) (j : Nat) :
    parentCount A b r j + 1 = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [parentCount, nodes_correct, List.length_map, List.length_range, Nat.pow_succ]
    omega

theorem parentCount_bound (A : List (Column m)) (b : Vec m) (r : Fin m)
    (n : Nat) (hn : n ≠ 0) :
    parentCount A b r (n.log2 + 1) < 2 * n := by
  have hc := parentCount_exact A b r (n.log2 + 1)
  rw [Nat.pow_succ] at hc
  have hl := Nat.log2_self_le hn
  omega

/-! ## The cancellation example x + y = 5 -/

def toy : List (Column 1) := [⟨fun _ => 1, false⟩, ⟨fun _ => 1, true⟩]

example : table toy (fun _ => 5) 3 zero = 0 := by decide
example : allLegs toy (fun _ => 5) 0 3 6 = [1,0,0,0,0,0] := by decide

end HookLean.Carry
