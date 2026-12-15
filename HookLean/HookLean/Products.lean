import HookLean.Carry

/-!
# §4.2. Balanced matrix products and the size of their entries

The input list is in **time order**. Its head acts first on a column
vector, so at a split we multiply the later block on the left. The two
blocks differ in length by at most one. No power-of-two padding is necessary.

A choice of the bits at one digit has at most one outgoing state for
each entering state. The outgoing weight is +1 or -1. This condition,
formalized below by `HasBits`, allows an entry bound independent of the
number of states. Matrices and vectors use integer entries throughout.
-/

namespace HookLean.Products

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (n : Nat) := Fin n → Vec n

variable {n : Nat}

private def isum {α : Type} (s : List α) (f : α → Int) : Int := (s.map f).sum

private theorem sum_add {α : Type} (s : List α) (f g : α → Int) :
    isum s (fun i => f i + g i) = isum s f + isum s g := by
  induction s with
  | nil => simp [isum]
  | cons i s ih =>
    simp only [isum, List.map_cons, List.sum_cons] at *
    rw [ih]
    omega

private theorem sum_mul {α : Type} (s : List α) (f : α → Int) (c : Int) :
    isum s f * c = isum s (fun i => f i * c) := by
  induction s with
  | nil => simp [isum]
  | cons i s ih =>
    simp only [isum, List.map_cons, List.sum_cons, Int.add_mul] at *
    rw [ih]

private theorem mul_sum {α : Type} (s : List α) (f : α → Int) (c : Int) :
    c * isum s f = isum s (fun i => c * f i) := by
  rw [Int.mul_comm, sum_mul]
  simp [Int.mul_comm]

private theorem swap_sums {α β : Type} (s : List α) (t : List β) (f : α → β → Int) :
    isum s (fun i => isum t (f i)) = isum t (fun j => isum s (fun i => f i j)) := by
  induction s with
  | nil => simp [isum]; induction t with
    | nil => rfl
    | cons x t th => simp [← th]
  | cons i s ih =>
    change isum t (f i) + isum s (fun k => isum t (f k)) =
      isum t (fun j => f i j + isum s (fun k => f k j))
    rw [ih, sum_add]

private theorem sum_indicator (s : List (Fin n)) (j : Fin n) (f : Vec n)
    (h : s.Nodup) :
    isum s (fun k => if k = j then f k else 0) = if j ∈ s then f j else 0 := by
  induction s with
  | nil => simp [isum]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.mp h
    change (if i = j then f i else 0) + isum s (fun k => if k = j then f k else 0) = _
    rw [ih hs]
    by_cases hij : i = j
    · subst i; simp [hi]
    · simp [hij, Ne.symm hij]

/-- Standard basis vector supported at the state j. -/
def basis (j : Fin n) : Vec n := fun i => if i = j then 1 else 0

def dot (v w : Vec n) : Int := isum (List.finRange n) (fun i => v i * w i)

theorem dot_basis (v : Vec n) (j : Fin n) : dot v (basis j) = v j := by
  have hi (k : Fin n) : v k * basis j k = if k = j then v k else 0 := by
    by_cases h : k = j <;> simp [basis, h]
  simp only [dot, hi]
  rw [sum_indicator _ _ _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange _)]

def mv (A : Mat n) (v : Vec n) : Vec n := fun i => dot (A i) v

def mul (A B : Mat n) : Mat n := fun i j => dot (A i) (fun k => B k j)

theorem mv_mul (A B : Mat n) (v : Vec n) : mv (mul A B) v = mv A (mv B v) := by
  funext i
  simp only [mv, mul, dot, sum_mul, mul_sum, Int.mul_assoc]
  rw [swap_sums]

/-- Sequential application to a column of initial counts. -/
def run (ms : List (Mat n)) (v : Vec n) : Vec n := ms.foldl (fun w M => mv M w) v

/-- Unbalanced product, used for the proof of the size estimate. -/
def serial : List (Mat n) → Mat n
  | [] => fun i => basis i
  | A :: ms => mul (serial ms) A

theorem serial_correct (ms : List (Mat n)) (v : Vec n) : mv (serial ms) v = run ms v := by
  induction ms generalizing v with
  | nil =>
    funext i
    change dot (basis i) v = v i
    simpa only [dot, Int.mul_comm] using dot_basis v i
  | cons A ms ih =>
    rw [serial, mv_mul, ih]
    rfl

/-- Divide the ordered list at its middle. The empty product is the identity. -/
def balanced (ms : List (Mat n)) : Mat n :=
  if _h : ms.length ≤ 1 then serial ms
  else
    let k := ms.length / 2
    mul (balanced (ms.drop k)) (balanced (ms.take k))
termination_by ms.length
decreasing_by all_goals simp <;> omega

theorem balanced_correct (ms : List (Mat n)) (v : Vec n) :
    mv (balanced ms) v = run ms v := by
  fun_induction balanced ms generalizing v with
  | case1 ms _ => exact serial_correct ms v
  | case2 ms _ k ihD ihT =>
    rw [mv_mul, ihT, ihD]
    unfold run
    rw [← List.foldl_append, List.take_append_drop]

theorem balanced_eq_serial (ms : List (Mat n)) : balanced ms = serial ms := by
  funext i j
  have h := congrFun ((balanced_correct ms (basis j)).trans
    (serial_correct ms (basis j)).symm) i
  simpa only [mv, dot_basis] using h

/-- Starting with one path at j, the count at i is the (i,j) entry. -/
theorem read_entry (ms : List (Mat n)) (i j : Fin n) :
    run ms (basis j) i = balanced ms i j := by
  rw [← balanced_correct]
  exact dot_basis _ _


/-- A bit assignment can fail the parity check. Otherwise it gives one
outgoing state and a Boolean telling whether to negate its contribution. -/
abbrev Choice (n : Nat) := Fin n → Option (Fin n × Bool)

private def outcome : Option (Fin n × Bool) → Vec n
  | none => fun _ => 0
  | some (k, neg) => fun i => basis k i * (if neg then -1 else 1)

/-- Count one-digit paths with signs. Distinct choices may induce the
same map or cancel. The list preserves such repetitions. -/
def transition (xs : List (Choice n)) : Mat n :=
  fun i j => isum xs (fun x => outcome (x j) i)

/-- A witness to an assignment budget of N binary variables per digit. -/
def HasBits (N : Nat) (M : Mat n) : Prop :=
  ∃ xs : List (Choice n), xs.length ≤ 2^N ∧ M = transition xs

private theorem abs_isum_le {α : Type} (s : List α) (f : α → Int) (b : Nat)
    (h : ∀ x, (f x).natAbs ≤ b) : (isum s f).natAbs ≤ b * s.length := by
  induction s with
  | nil => simp [isum]
  | cons x s ih =>
    change (f x + isum s f).natAbs ≤ b * (s.length + 1)
    rw [Nat.mul_succ, Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h x) ih)

private theorem one_choice (u : Vec n) (b : Nat) (h : ∀ i, (u i).natAbs ≤ b)
    (a : Option (Fin n × Bool)) : (dot u (outcome a)).natAbs ≤ b := by
  match a with
  | none =>
    have hz (s : List (Fin n)) : isum s (fun _ => 0) = 0 := by
      induction s with
      | nil => rfl
      | cons i s ih => change 0 + isum s (fun _ => 0) = 0; rw [ih]; rfl
    simp [dot, outcome, hz]
  | some (k, neg) =>
    have hc (c : Int) : dot u (fun i => basis k i * c) = u k * c := by
      rw [← dot_basis u k]
      simp only [dot, sum_mul, Int.mul_assoc]
    rw [outcome, hc, Int.natAbs_mul]
    cases neg <;> simpa using h k

/-- A right factor with at most K deterministic choices increases the
largest absolute entry by a factor at most K, independently of n. -/
theorem mul_transition_bound (A : Mat n) (xs : List (Choice n)) (b : Nat)
    (h : ∀ i j, (A i j).natAbs ≤ b) (i j : Fin n) :
    ((mul A (transition xs)) i j).natAbs ≤ b * xs.length := by
  simp only [mul, transition, dot, mul_sum]
  rw [swap_sums]
  apply abs_isum_le
  intro x
  exact one_choice (A i) b (h i) (x j)

/-- For a block of t successive matrices, each entry is bounded by 2^(Nt). -/
theorem entry_bound (N : Nat) (ms : List (Mat n)) (h : ∀ M ∈ ms, HasBits N M)
    (i j : Fin n) : (balanced ms i j).natAbs ≤ 2 ^ (N * ms.length) := by
  rw [balanced_eq_serial]
  induction ms generalizing i j with
  | nil =>
    change (basis i j).natAbs ≤ _
    by_cases hji : j = i <;> simp [basis, hji]
  | cons M ms ih =>
    obtain ⟨xs, hxs, rfl⟩ := h M List.mem_cons_self
    have ht : ∀ A ∈ ms, HasBits N A := fun A hA => h A (List.mem_cons_of_mem _ hA)
    rw [serial, List.length_cons, Nat.mul_succ, Nat.pow_add]
    exact Nat.le_trans (mul_transition_bound _ xs _ (ih ht) i j)
      (Nat.mul_le_mul_left _ hxs)

/-- At most Nt+1 magnitude bits, with one additional bit if the sign is stored. -/
theorem entry_bits (N : Nat) (ms : List (Mat n)) (h : ∀ M ∈ ms, HasBits N M)
    (i j : Fin n) : (balanced ms i j).natAbs.log2 + 1 ≤ N * ms.length + 1 := by
  by_cases he : (balanced ms i j).natAbs = 0
  · simp [he]
  · apply Nat.succ_le_of_lt
    rw [Nat.log2_lt he]
    exact Nat.lt_of_le_of_lt (entry_bound N ms h i j)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))


/-! ## The actual carry matrices

An injective list of states is represented by a map out of Fin n. There
is no need for the list to have any particular order. For equality to
the full calculation the list has to contain each carry in the box.
The height estimate below works even for a list omitting some carries.
-/

variable {m : Nat}

def unitAt (c : Carry.Vec m) : Carry.Table m :=
  fun w => if ∀ i, w i = c i then 1 else 0

/-- Embed a finite count vector as a zero-extended table. -/
def extend (c : Fin n → Carry.Vec m) (v : Vec n) : Carry.Table m :=
  fun w => dot (fun j => unitAt (c j) w) v

theorem extend_at (c : Fin n → Carry.Vec m) (hin : Function.Injective c)
    (v : Vec n) (i : Fin n) : extend c v (c i) = v i := by
  have he (j : Fin n) : unitAt (c j) (c i) = basis i j := by
    have hiff : (∀ k, c i k = c j k) ↔ j = i :=
      ⟨fun e => hin (funext e).symm, fun e => e ▸ fun _ => rfl⟩
    simp [unitAt, hiff, basis]
  simp only [extend, he]
  simpa only [dot, Int.mul_comm] using dot_basis v i

theorem extend_outside (c : Fin n → Carry.Vec m) (v : Vec n) (w : Carry.Vec m)
    (h : ∀ i, c i ≠ w) : extend c v w = 0 := by
  have he (i : Fin n) : unitAt (c i) w * v i = 0 := by
    have hn : ¬∀ k, w k = c i k := fun e => h i (funext e).symm
    simp [unitAt, hn]
  unfold extend dot
  simp only [he]
  generalize List.finRange n = s
  induction s with
  | nil => rfl
  | cons i s ih => change 0 + isum s (fun _ => 0) = 0; rw [ih]; rfl

private theorem scan_extend (c : Fin n → Carry.Vec m) (v : Vec n)
    (vs : List (Carry.Column m)) (w : Carry.Vec m) :
    Carry.scan 1 vs (extend c v) w =
      dot (fun j => Carry.scan 1 vs (unitAt (c j)) w) v := by
  induction vs generalizing w with
  | nil => rfl
  | cons a vs ih =>
    have he (T : Carry.Table m) :
        Carry.scan 1 (a :: vs) T w = Carry.update 1 a (Carry.scan 1 vs T) w := rfl
    simp only [he, Carry.update, ih, dot]
    split
    · simp only [Int.add_mul, sum_add, mul_sum, Int.mul_assoc]
    · simp

def digitMatrix (c : Fin n → Carry.Vec m) (A : List (Carry.Column m))
    (b : Carry.Vec m) (t : Nat) : Mat n :=
  fun i j => Carry.scan 1 (Carry.active A t) (unitAt (c j)) (Carry.pick b t (c i))

theorem mv_digit (c : Fin n → Carry.Vec m) (A : List (Carry.Column m))
    (b : Carry.Vec m) (t : Nat) (v : Vec n) (i : Fin n) :
    mv (digitMatrix c A b t) v i =
      Carry.scan 1 (Carry.active A t) (extend c v) (Carry.pick b t (c i)) :=
  (scan_extend ..).symm

/-- Matrices for the first L digits, in increasing digit order. -/
def matrices (c : Fin n → Carry.Vec m) (A : List (Carry.Column m))
    (b : Carry.Vec m) (L : Nat) : List (Mat n) :=
  (List.range L).map (digitMatrix c A b)

theorem run_table (c : Fin n → Carry.Vec m) (hin : Function.Injective c)
    (D : Nat) (hd : 0 < D) (cover : ∀ w, (∀ i, w i < D) → ∃ j, c j = w)
    (A : List (Carry.Column m)) (hr : ∀ i, Carry.rowSum A i ≤ D)
    (b : Carry.Vec m) (L : Nat) :
    run (matrices c A b L) (fun i => Carry.start (c i)) =
      fun i => Carry.table A b L (c i) := by
  induction L with
  | zero => rfl
  | succ t ih =>
    have ht : extend c (fun i => Carry.table A b t (c i)) = Carry.table A b t := by
      funext w
      by_cases hw : ∃ i, c i = w
      · obtain ⟨i,rfl⟩ := hw
        exact extend_at c hin _ i
      · rw [extend_outside c _ w (fun i e => hw ⟨i,e⟩)]
        by_cases h : Carry.table A b t w = 0
        · exact h.symm
        · exact False.elim (hw (cover w (fun i => Carry.carry_bound A b D hd i (hr i) t w h)))
    rw [show matrices c A b (t+1) = matrices c A b t ++ [digitMatrix c A b t] by
      simp [matrices, List.range_succ]]
    rw [run, List.foldl_append]
    change mv (digitMatrix c A b t)
      (run (matrices c A b t) (fun i => Carry.start (c i))) = _  -- foldl over append
    rw [ih]
    funext i
    rw [mv_digit, ht, Carry.table]


/-- Equation (4.6) equals the full signed enumeration at the original
target, whenever the targets fit L digits and c covers the carry box. -/
theorem balanced_exact (c : Fin n → Carry.Vec m) (hin : Function.Injective c)
    (D : Nat) (hd : 0 < D) (cover : ∀ w, (∀ i, w i < D) → ∃ j, c j = w)
    (A : List (Carry.Column m)) (hr : ∀ i, Carry.rowSum A i ≤ D)
    (b : Carry.Vec m) (L : Nat) (hb : ∀ i, b i < 2^L)
    (z : Fin n) (hz : c z = Carry.zero) :
    balanced (matrices c A b L) z z = Carry.histogram (Carry.assignments A L) b := by
  have hs : (fun i => Carry.start (c i)) = basis z := by
    funext i
    have hiff : (∀ k, c i k = 0) ↔ i = z := by
      constructor
      · intro he
        apply hin
        rw [hz]
        exact funext he
      · intro e
        rw [e,hz]
        exact fun _ => rfl
    simp [Carry.start, basis, hiff]
  rw [← read_entry, ← hs, run_table c hin D hd cover A hr b L]
  change Carry.table A b L (c z) = _
  rw [hz, Carry.exact_count A b L hb]

/-- Maximum norm bound for each digit matrix, directly from (4.3). -/
theorem digit_norm (c : Fin n → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (t B : Nat)
    (v : Vec n) (hv : ∀ i, (v i).natAbs ≤ B) (i : Fin n) :
    (mv (digitMatrix c A b t) v i).natAbs ≤ B * 2^A.length := by
  have he (w : Carry.Vec m) : (extend c v w).natAbs ≤ B := by
    by_cases hw : ∃ j, c j = w
    · obtain ⟨j, rfl⟩ := hw
      rw [extend_at c hin v j]
      exact hv j
    · rw [extend_outside c v w (fun j e => hw ⟨j,e⟩)]
      exact Nat.zero_le B
  rw [mv_digit]
  exact Nat.le_trans (Carry.scan_abs_bound _ B he _ _)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ A)))

/-- Arbitrary blocks of digit matrices, including all internal nodes of
the balanced product tree, satisfy the same height bound as in §4.2.
No assumption about the size of a single matrix entry is required. -/
theorem digit_block_bound (c : Fin n → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (digits : List Nat) (i j : Fin n) :
    (balanced (digits.map (digitMatrix c A b)) i j).natAbs ≤ 2^(A.length * digits.length) := by
  have h (ds : List Nat) (B : Nat) (v : Vec n) (hv : ∀ k, (v k).natAbs ≤ B) :
      (run (ds.map (digitMatrix c A b)) v i).natAbs ≤ B * 2^(A.length * ds.length) := by
    induction ds generalizing v B with
    | nil => simpa [run] using hv i
    | cons d ds ih =>
      rw [List.length_cons, Nat.mul_succ, Nat.add_comm (A.length * ds.length),
        Nat.pow_add, ← Nat.mul_assoc]
      exact ih _ _ (digit_norm c hin A b d B v hv)
  have hb (k : Fin n) : (basis j k).natAbs ≤ 1 := by
    by_cases e : k = j <;> simp [basis, e]
  rw [← read_entry]
  simpa only [Nat.one_mul] using h digits 1 (basis j) hb

end HookLean.Products

namespace HookLean.Products

/-! ## Explicit indexing of the carry box by base-D digits -/

def unpack (D : Nat) : (m : Nat) → Nat → Carry.Vec m
  | 0, _ => Fin.elim0
  | m+1, q => Fin.cases (q % D) (unpack D m (q / D))

def box (D m : Nat) (i : Fin (D^m)) : Carry.Vec m := unpack D m i.val

theorem box_injective (D m : Nat) (hd : 0 < D) : Function.Injective (box D m) := by
  induction m with
  | zero =>
    intro i j _
    have hi : i.val < 1 := i.isLt
    have hj : j.val < 1 := j.isLt
    exact Fin.ext (by omega)
  | succ m ih =>
    intro i j h
    have div (a : Fin (D^(m+1))) : a.val / D < D^m :=
      (Nat.div_lt_iff_lt_mul hd).mpr (by rw [← Nat.pow_succ]; exact a.isLt)
    have r : i.val % D = j.val % D := by simpa [box, unpack] using congrFun h 0
    have q : (⟨i.val / D, div i⟩ : Fin (D^m)) = ⟨j.val / D, div j⟩ := by
      apply ih
      funext k
      simpa [box, unpack] using congrFun h k.succ
    have dq : i.val / D = j.val / D := congrArg Fin.val q
    apply Fin.ext
    exact (Nat.mod_add_div i.val D).symm.trans (by rw [r,dq,Nat.mod_add_div])

theorem box_cover (D m : Nat) (hd : 0 < D)
    (w : Carry.Vec m) (hw : ∀ k, w k < D) : ∃ j, box D m j = w := by
  induction m with
  | zero => exact ⟨⟨0, Nat.pow_pos hd⟩, funext fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨j, hj⟩ := ih (fun k => w k.succ) (fun k => hw k.succ)
    have h0 := hw 0
    have lt : w 0 + D * j.val < D^(m+1) := by
      have h := Nat.mul_le_mul_left D j.isLt
      rw [Nat.mul_succ] at h
      rw [Nat.pow_succ']
      omega
    refine ⟨⟨_, lt⟩, ?_⟩
    funext k
    cases k using Fin.cases with
    | zero => simp [box, unpack, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      simpa [box, unpack, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt h0] using congrFun hj i

theorem box_zero (D m : Nat) (hd : 0 < D) :
    box D m ⟨0, Nat.pow_pos hd⟩ = Carry.zero := by
  induction m with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [box, unpack, Carry.zero]
    | succ i => simpa [box, unpack, Carry.zero] using congrFun ih i

/-- Fully indexed form of (4.6). The matrices have precisely D^m states. -/
theorem box_exact {m : Nat} (D : Nat) (hd : 0 < D) (A : List (Carry.Column m))
    (hr : ∀ i, Carry.rowSum A i ≤ D) (b : Carry.Vec m) (L : Nat)
    (hb : ∀ i, b i < 2^L) :
    balanced (matrices (box D m) A b L) ⟨0, Nat.pow_pos hd⟩ ⟨0, Nat.pow_pos hd⟩ =
      Carry.histogram (Carry.assignments A L) b :=
  balanced_exact _ (box_injective D m hd) D hd (box_cover D m hd) A hr b L hb _ (box_zero D m hd)

end HookLean.Products
