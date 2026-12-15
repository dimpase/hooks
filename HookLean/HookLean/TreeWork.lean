import HookLean.StateBound

/-!
# Arithmetic work of the balanced matrix products in §4.2

The instrumented product below bisects the input, rounding the two sizes in
opposite directions as in `Products.balanced`. A leaf returns its matrix.
We count one multiply-and-accumulate per term in each dot product. At a
node with t digits, each such operation is charged at the signed precision
`(N+2)*t`. The bound covers even partial dot products of digit matrices.

The scalar bit-price is a hypothesis. This model does not verify a
multiplication implementation, memory costs, or construction of the digit
matrices. It counts the matrix products after the leaves have been built.
-/

namespace HookLean.TreeWork

open HookLean.Products

variable {q m : Nat}

/-- We allocate at least one bit even for zero. -/
def bits (s : Nat) : Nat := s.log2 + 1

/-- Enough space for the magnitude and sign of an entry in a nonempty block. -/
def precision (N t : Nat) : Nat := (N + 2) * t

/-! ## Bounds valid even during the accumulation of a dot product -/

private theorem run_bound (c : Fin q → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (ts : List Nat)
    (B : Nat) (v : Vec q) (hv : ∀ k, (v k).natAbs ≤ B) (i : Fin q) :
    (run (ts.map (digitMatrix c A b)) v i).natAbs ≤ B * 2^(A.length * ts.length) := by
  induction ts generalizing v B with
  | nil => simpa [run] using hv i
  | cons d ds ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (A.length * ds.length),
      Nat.pow_add, ← Nat.mul_assoc]
    exact ih _ _ (digit_norm c hin A b d B v hv)

/-- The dot product restricted to any set of middle states. A prefix of
the summation corresponds to a partial sum, and a singleton to one term. -/
def partialDot (hi lo : Mat q) (keep : Fin q → Bool) (i j : Fin q) : Int :=
  dot (hi i) (fun k => if keep k then lo k j else 0)

def block (c : Fin q → Carry.Vec m) (A : List (Carry.Column m))
    (b : Carry.Vec m) (ts : List Nat) : Mat q :=
  balanced (ts.map (digitMatrix c A b))

theorem partial_bound (c : Fin q → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (lo hi : List Nat)
    (keep : Fin q → Bool) (i j : Fin q) :
    (partialDot (block c A b hi) (block c A b lo) keep i j).natAbs ≤
      2^(A.length * (lo.length + hi.length)) := by
  let v : Vec q := fun k => if keep k then block c A b lo k j else 0
  have hv : ∀ k, (v k).natAbs ≤ 2^(A.length * lo.length) := by
    intro k
    unfold v
    split
    · exact digit_block_bound c hin A b lo k j
    · exact Nat.zero_le _
  change (mv (balanced _) v i).natAbs ≤ _
  rw [balanced_correct, Nat.mul_add, Nat.pow_add]
  exact run_bound c hin A b hi _ v hv i

theorem signed_width {x : Int} {N t : Nat} (ht : 0 < t)
    (hx : x.natAbs ≤ 2^(N*t)) : bits x.natAbs + 1 ≤ precision N t := by
  have hw : x.natAbs.log2 ≤ N*t := by
    by_cases he : x.natAbs = 0
    · simp [he]
    · apply Nat.le_of_lt_succ
      rw [Nat.log2_lt he]
      exact Nat.lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  rw [precision, Nat.add_mul, bits]
  omega

theorem partial_width (c : Fin q → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (lo hi : List Nat)
    (ht : 0 < lo.length + hi.length) (keep : Fin q → Bool) (i j : Fin q) :
    bits (partialDot (block c A b hi) (block c A b lo) keep i j).natAbs + 1 ≤
      precision A.length (lo.length + hi.length) :=
  signed_width ht (partial_bound c hin A b lo hi keep i j)

theorem input_width (c : Fin q → Carry.Vec m) (hin : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (ds : List Nat)
    {t : Nat} (ht : 0 < t) (hle : ds.length ≤ t) (i j : Fin q) :
    bits (block c A b ds i j).natAbs + 1 ≤ precision A.length t :=
  signed_width ht (Nat.le_trans (digit_block_bound c hin A b ds i j)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left A.length hle)))

/-! ## The instrumented product -/

/-- Cost is charged only for an internal node, never for an identity at a leaf. -/
def compute (price : Nat → Nat) (N : Nat) (ms : List (Mat q)) : Mat q × Nat :=
  if _h : ms.length ≤ 1 then
    (ms.headD (fun i => basis i), 0)
  else
    let k := ms.length / 2
    let hi := compute price N (ms.drop k)
    let lo := compute price N (ms.take k)
    (mul hi.1 lo.1, hi.2 + lo.2 + q^3 * price (precision N ms.length))
termination_by ms.length
decreasing_by all_goals simp <;> omega

private theorem leaf (ms : List (Mat q)) (h : ms.length ≤ 1) :
    ms.headD (fun i => basis i) = serial ms := by
  match ms with
  | [] => rfl
  | [M] =>
    funext i j
    change M i j = dot (basis i) (fun k => M k j)
    simpa only [dot, Int.mul_comm] using (dot_basis (fun k => M k j) i).symm
  | _ :: _ :: _ => simp at h

theorem compute_result (price : Nat → Nat) (N : Nat) (ms : List (Mat q)) :
    (compute price N ms).1 = balanced ms := by
  fun_induction compute price N ms with
  | case1 ms h => rw [balanced, dite_eq_left h]; exact leaf ms h
  | case2 ms h k hi lo ih₁ ih₂ =>
    rw [balanced, dite_eq_right h]
    dsimp only [hi, lo, k] at *
    rw [ih₁, ih₂]

/-- Dense multiplication uses q³ multiply-and-accumulates per internal node. -/
theorem count_operations (N : Nat) (ms : List (Mat q)) :
    (compute (fun _ => 1) N ms).2 = q^3 * (ms.length - 1) := by
  fun_induction compute (fun _ => 1) N ms with
  | case1 ms h => simp [Nat.sub_eq_zero_of_le h]
  | case2 ms h k hi lo ih₁ ih₂ =>
    dsimp only [hi, lo, k] at *
    rw [ih₁, ih₂, ← Nat.mul_add, ← Nat.mul_add, List.length_drop, List.length_take]
    congr 1
    omega


/-! ## Summing the charges -/

/-- If a block of t leaves is charged at most K t, then there are at most
h levels paying K times the total leaf count whenever the tree has ≤ 2^h leaves. -/
theorem depth_bound (price : Nat → Nat) (N K h : Nat)
    (hp : ∀ t, 1 < t → t ≤ 2^h → price (precision N t) ≤ K*t)
    (ms : List (Mat q)) (hm : ms.length ≤ 2^h) :
    (compute price N ms).2 ≤ q^3 * K * ms.length * h := by
  induction h generalizing ms with
  | zero =>
    rw [compute, dite_eq_left (by simpa using hm)]
    exact Nat.zero_le _
  | succ h ih =>
    rw [compute]
    split
    · exact Nat.zero_le _
    next hs =>
      have div : ms.length/2 ≤ 2^h := by rw [Nat.pow_succ] at hm; omega
      have sub : ms.length - ms.length/2 ≤ 2^h := by rw [Nat.pow_succ] at hm; omega
      have hp' : ∀ t, 1 < t → t ≤ 2^h → price (precision N t) ≤ K*t :=
        fun t ht hu => hp t ht (Nat.le_trans hu (Nat.pow_le_pow_right (by decide) (by omega)))
      have hh := ih hp' (ms.drop (ms.length/2)) (by rw [List.length_drop]; exact sub)
      have hl := ih hp' (ms.take (ms.length/2)) (by rw [List.length_take]; omega)
      have cost := Nat.mul_le_mul_left (q^3) (hp ms.length (by omega) hm)
      apply Nat.le_trans (Nat.add_le_add (Nat.add_le_add hh hl) cost)
      rw [← Nat.add_mul, ← Nat.mul_add, List.length_drop, List.length_take,
        show ms.length - ms.length/2 + min (ms.length/2) ms.length = ms.length by omega,
        Nat.mul_succ, ← Nat.mul_assoc]
      exact Nat.le_refl _

/-- A hypothesis about the charge for a signed multiply-and-accumulate,
including its addition. This is the sole fast-arithmetic assumption. -/
def Fast (price : Nat → Nat) (C : Nat) : Prop :=
  ∀ s, 0 < s → price s ≤ C * s * bits s

/-- For traversing the original list of L digits we can also charge
by its address width. Even the smallest internal blocks then have
enough space to name a position in the full input. -/
def FastAt (price : Nat → Nat) (C L : Nat) : Prop :=
  ∀ s, 0 < s → price s ≤ C * s * max (bits s) (bits L)

theorem Fast.atLength {price : Nat → Nat} {C : Nat} (h : Fast price C) (L : Nat) :
    FastAt price C L :=
  fun s hs => Nat.le_trans (h s hs) (Nat.mul_le_mul_left _ (Nat.le_max_left _ _))

theorem bits_le (u s : Nat) (hu : 0 < u) (hs : 0 < s) {h : Nat} (hle : s ≤ u * 2^h) :
    bits s ≤ bits u + h := by
  have hx : u < 2^(bits u) := (Nat.log2_lt (Nat.ne_of_gt hu)).mp (Nat.lt_succ_self _)
  have ht : s < 2^(bits u + h) := by
    rw [Nat.pow_add]
    exact Nat.lt_of_le_of_lt hle (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _))
  exact Nat.succ_le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hs)).mpr ht)

theorem bit_work_at (price : Nat → Nat) (C N : Nat)
    (ms : List (Mat q)) (hL : 0 < ms.length) (hf : FastAt price C ms.length) :
    (compute price N ms).2 ≤
      q^3 * (C * (N+2) * (bits (N+2) + 1) * ms.length * (bits ms.length)^2) := by
  let h := bits ms.length
  let K := C * (N+2) * (bits (N+2) + 1) * h
  have hm : ms.length ≤ 2^h :=
    Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hL)).mp (Nat.lt_succ_self _))
  have hp (t : Nat) (ht : 1 < t) (hu : t ≤ 2^h) : price (precision N t) ≤ K*t := by
    have hs : 0 < precision N t := Nat.mul_pos (by omega) (by omega)
    have hh : 1 ≤ h := Nat.le_add_left _ _
    have hbits := bits_le (N+2) (precision N t) (by omega) hs
      (Nat.mul_le_mul_left _ hu)
    have hb : bits (precision N t) ≤ (bits (N+2) + 1) * h := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans hbits (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hh) _)
    apply Nat.le_trans (hf _ hs)
    have hm : max (bits (precision N t)) (bits ms.length) ≤ (bits (N+2)+1)*h :=
      Nat.max_le.mpr ⟨hb,Nat.le_mul_of_pos_left _ (Nat.succ_pos _)⟩
    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
    unfold K precision
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (depth_bound price N K h hp ms hm)
  unfold K h
  rw [Nat.pow_two]
  exact Nat.le_of_eq (by ac_rfl)


theorem bit_work (price : Nat → Nat) (C N : Nat) (hf : Fast price C)
    (ms : List (Mat q)) (hL : 0 < ms.length) :
    (compute price N ms).2 ≤
      q^3 * (C * (N+2) * (bits (N+2) + 1) * ms.length * (bits ms.length)^2) :=
  bit_work_at price C N ms hL (hf.atLength _)

/-! ## Paired systems and their permutation triples -/

open HookLean.Paired HookLean.StateBound

/-- Signed entry at zero and the charge for the matrix products producing it. -/
def term (price : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    Int × Nat :=
  let m := 2*(a.length + b.length + c.length)
  let z : Fin ((8*k^2)^m) := ⟨0, Nat.pow_pos (width_pos hk)⟩
  let A := system a.length b.length c.length
  let ms := matrices (box (8*k^2) m) A (rhs a b c) (bits n)
  let out := compute price A.length ms
  (phase a b c * out.1 z z, out.2)

theorem term_result (price : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) :
    (term price k hk a b c n).1 = matrixTerm k hk a b c n := by
  simp only [term, compute_result, matrixTerm, bits]

/-- Erasure of the charges gives the original signed formula. -/
theorem result (price : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) (hn : n ≠ 0) (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    sumPlans a b c (fun x y z => (term price k hk x y z n).1) = signedFormula a b c n := by
  simp only [term_result]
  exact matrix_sum_correct k hk a b c hd he hf n hn ha hb hc

def scalarFactor (C N L : Nat) := C * (N+2) * (bits (N+2) + 1) * L * (bits L)^2

private theorem scalar_mono (C N P L : Nat) (h : N ≤ P) :
    scalarFactor C N L ≤ scalarFactor C P L := by
  have h' := bits_le (P+2) (N+2) (by omega) (by omega) (h := 0)
    (by rw [Nat.pow_zero, Nat.mul_one]; omega)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.mul_le_mul_left _ (by omega)) (by omega)))

theorem term_work_at (price : Nat → Nat) (C : Nat)
    (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat)
    (hp : FastAt price C (bits n)) :
    (term price k hk a b c n).2 ≤
      ((8*k^2)^(2*(a.length+b.length+c.length)))^3 *
        scalarFactor C (8*k^3+3*k) (bits n) := by
  let A := system a.length b.length c.length
  let ms := matrices (box (8*k^2) _) A (rhs a b c) (bits n)
  have hl : ms.length = bits n := by simp only [ms, matrices, List.length_map, List.length_range]
  have h := bit_work_at price C A.length ms (by rw [hl]; exact Nat.succ_pos _) (by rwa [hl])
  rw [hl] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (scalar_mono _ _ _ _
    (column_count _ _ _ k hd he hf)))

theorem term_work (price : Nat → Nat) (C : Nat) (hp : Fast price C)
    (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (term price k hk a b c n).2 ≤
      ((8*k^2)^(2*(a.length+b.length+c.length)))^3 *
        scalarFactor C (8*k^3+3*k) (bits n) :=
  term_work_at price C k hk a b c hd he hf n (hp.atLength _)

/-- Product work summed over the actual list of signed permutation plans. -/
def allWork (price : Nat → Nat) (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Nat :=
  ((pairs (plans a) (pairs (plans b) (plans c))).map fun p =>
     (term price k hk p.1.2 p.2.1.2 p.2.2.2 n).2).sum

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (List.mem_cons_of_mem x hy))) (h x List.mem_cons_self)

/-- The explicit factorial count and the cube of the matrix dimension. -/
theorem factorial_work (price : Nat → Nat) (C : Nat) (hp : Fast price C)
    (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    allWork price k hk a b c n ≤
      fact a.length * fact b.length * fact c.length *
        ((8*k^2)^(2*(a.length+b.length+c.length)))^3 * scalarFactor C (8*k^3+3*k) (bits n) := by
  rw [allWork, ← triple_count, Nat.mul_assoc]
  apply sum_bound
  intro p h
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  obtain ⟨y,hy,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  have hw := term_work price C hp k hk x.2 y.2 z.2
    (by rw [plan_rank hx]; exact hd) (by rw [plan_rank hy]; exact he)
    (by rw [plan_rank hz]; exact hf) n
  rw [plan_rank hx, plan_rank hy, plan_rank hz] at hw
  exact hw

/-- For L = bits n, all dependence on L is confined to L · (bits L)².
The bound includes all three factorials via the explicit rank exponent. -/
theorem rank_work (price : Nat → Nat) (C : Nat) (hp : Fast price C)
    (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    allWork price k hk a b c n ≤
      2^(72*k + bits k*(39*k)) *
        (C * (8*k^3+3*k+2) * (bits (8*k^3+3*k+2) + 1) * bits n * (bits (bits n))^2) :=
  Nat.le_trans (factorial_work price C hp k hk a b c hd he hf n)
    (Nat.mul_le_mul_right _ (cubic_rank_factor _ _ _ k hk hd he hf))

end HookLean.TreeWork
