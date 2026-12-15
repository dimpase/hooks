import HookLean.Carry

/-!
# Signed binary column updates (Sections 4.1–4.2)

An integer-valued table is extended by zero outside the intended states.
The recurrence is specified as a function. The proof compares it with the
exhaustive weighted sum over bit assignments, including their multiplicities.
No finiteness, sign, or sparsity assumptions on the matrix entries are needed.
-/

namespace HookLean.Columns

variable {ι : Type}

abbrev Vec (ι : Type) := ι → Int
abbrev Table (ι : Type) := Vec ι → Int

structure Column (ι : Type) where
  entry : Vec ι
  signed : Bool

def eps (v : Column ι) : Int := if v.signed then -1 else 1

/-- Exactly the two choices in (4.3). -/
def update (v : Column ι) (W : Table ι) : Table ι :=
  fun w => W w + eps v * W (fun i => w i - v.entry i)

/-- Columns are processed from right to left. -/
def scan (vs : List (Column ι)) (W : Table ι) : Table ι :=
  vs.foldr update W

/-- Negative columns may only take a nonzero bit in the units place. -/
def active (j : Nat) (vs : List (Column ι)) : List (Column ι) :=
  if j = 0 then vs else vs.filter (fun v => !v.signed)

theorem mem_active (v : Column ι) (j : Nat) (vs : List (Column ι)) :
    v ∈ active j vs ↔ v ∈ vs ∧ (j = 0 ∨ v.signed = false) := by
  by_cases h : j = 0 <;> simp [active, h]

/-- Exhaustive list of bit masks. -/
def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).map (false :: ·) ++ (masks n).map (true :: ·)

@[simp] theorem mem_masks (y : List Bool) (n : Nat) :
    y ∈ masks n ↔ y.length = n := by
  induction n generalizing y with
  | zero => simp [masks]
  | succ n ih =>
    cases y with
    | nil => simp [masks]
    | cons b ys => cases b <;> simp [masks, ih]

private theorem nodup_prepend (b : Bool) (xs : List (List Bool)) (h : xs.Nodup) :
    (xs.map (b :: ·)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at h
    simp [ih h.2, h.1]

theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih =>
    refine List.nodup_append.mpr ⟨nodup_prepend false _ ih, nodup_prepend true _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

@[simp] theorem masks_length (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => simp [masks]
  | succ n ih => simp [masks, ih, Nat.pow_succ, Nat.mul_two]

/-- Column sum A y. The masks used below always have the required length. -/
def image : List (Column ι) → List Bool → Vec ι
  | v :: vs, true :: ys => fun i => v.entry i + image vs ys i
  | _ :: vs, false :: ys => image vs ys
  | _, _ => fun _ => 0

/-- Product of the signs of the selected columns. -/
def weight : List (Column ι) → List Bool → Int
  | v :: vs, true :: ys => eps v * weight vs ys
  | _ :: vs, false :: ys => weight vs ys
  | _, _ => 1

private theorem mul_sum {α : Type} (xs : List α) (k : Int) (f : α → Int) :
    k * (xs.map f).sum = (xs.map (fun x => k * f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Int.mul_add, ih]

/-- The column recurrence computes the signed sum over precisely the 2^N choices. -/
theorem scan_eq (vs : List (Column ι)) (W : Table ι) (w : Vec ι) :
    scan vs W w = ((masks vs.length).map fun y =>
      weight vs y * W (fun i => w i - image vs y i)).sum := by
  induction vs generalizing w with
  | nil => simp [scan, masks, weight, image]
  | cons v vs ih =>
    change scan vs W w + eps v * scan vs W (fun i => w i - v.entry i) = _
    rw [ih, ih, mul_sum]
    simp only [List.length_cons, masks, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, image, weight, Int.mul_assoc, Int.sub_sub]

/-- Read out one parity class as in (4.4). -/
def step (vs : List (Column ι)) (j : Nat) (b : Vec ι) (W : Table ι) : Table ι :=
  fun c => scan (active j vs) W (fun i => 2 * c i + b i)

theorem step_eq (vs : List (Column ι)) (j : Nat) (b : Vec ι) (W : Table ι) (c : Vec ι) :
    step vs j b W c = ((masks (active j vs).length).map fun y =>
      weight (active j vs) y * W (fun i => 2*c i + b i - image (active j vs) y i)).sum :=
  scan_eq _ _ _


/-- Process right-hand-side digits in order from least significant to most. -/
def run (vs : List (Column ι)) : Nat → List (Vec ι) → Table ι → Table ι
  | _, [], W => W
  | j, b :: bs, W => run vs (j+1) bs (step vs j b W)

/-- In a mask history, excess is the binary positional sum of A y minus
the right-hand-side digits. Different histories can have the same excess. -/
structure Path (ι : Type) where
  coeff : Int
  excess : Vec ι

/-- A slow, exhaustive specification of the signed count. Form all histories
by adjoining the low digit to each possible history of the remaining digits. -/
def paths (vs : List (Column ι)) : Nat → List (Vec ι) → List (Path ι)
  | _, [] => [⟨1, fun _ => 0⟩]
  | j, b :: bs =>
    let cols := active j vs
    (paths vs (j+1) bs).flatMap fun h =>
      (masks cols.length).map fun y =>
        ⟨h.coeff * weight cols y, fun i => 2*h.excess i + image cols y i - b i⟩

private theorem flat_sum {α β : Type} (xs : List α) (ys : α → List β) (f : β → Int) :
    ((xs.flatMap ys).map f).sum =
      (xs.map fun x => ((ys x).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Full signed expansion for arbitrary initial and final carries. -/
theorem run_eq (vs : List (Column ι)) (j : Nat) (bs : List (Vec ι)) (W : Table ι) (c : Vec ι) :
    run vs j bs W c = ((paths vs j bs).map fun h =>
      h.coeff * W (fun i => 2^bs.length * c i - h.excess i)).sum := by
  induction bs generalizing j W with
  | nil => simp [run, paths]
  | cons b bs ih =>
    rw [run, ih, paths]
    rw [flat_sum]
    congr 1
    apply List.map_congr_left
    intro h _
    rw [step_eq, mul_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro y _
    dsimp only [Function.comp_def]
    rw [Int.mul_assoc]
    congr 2
    apply congrArg W
    funext i
    rw [List.length_cons, Int.pow_succ]
    grind

/-- Unit vector at carry zero. -/
def initial [DecidableEq (Vec ι)] : Table ι :=
  fun c => if c = (fun _ => 0) then 1 else 0

/-- At carry zero, the result counts precisely histories with zero excess.
Thus all intermediate cancellations are valid, including opposite signs. -/
theorem run_zero [DecidableEq (Vec ι)] (vs : List (Column ι)) (bs : List (Vec ι)) :
    run vs 0 bs initial (fun _ => 0) =
      ((paths vs 0 bs).map fun h =>
        if h.excess = (fun _ => 0) then h.coeff else 0).sum := by
  rw [run_eq]
  congr 1
  apply List.map_congr_left
  intro h _
  by_cases e : h.excess = (fun _ => 0)
  · simp [initial, e]
  · have hn : (fun i => -h.excess i) ≠ (fun _ => 0) := by
      intro hz
      apply e
      funext i
      simpa using congrFun hz i
    simp [initial, e, hn]


/-- Linearity over the integers. -/
theorem scan_linear (vs : List (Column ι)) (r s : Int) (U V : Table ι) (w : Vec ι) :
    scan vs (fun x => r * U x + s * V x) w =
      r * scan vs U w + s * scan vs V w := by
  induction vs generalizing w with
  | nil => rfl
  | cons v vs ih =>
    change update v (scan vs _) w = r * update v (scan vs U) w + s * update v (scan vs V) w
    unfold update
    rw [ih, ih]
    grind

theorem run_linear (vs : List (Column ι)) (j : Nat) (bs : List (Vec ι))
    (r s : Int) (U V : Table ι) (w : Vec ι) :
    run vs j bs (fun x => r * U x + s * V x) w =
      r * run vs j bs U w + s * run vs j bs V w := by
  induction bs generalizing j U V with
  | nil => rfl
  | cons b bs ih =>
    have hs : step vs j b (fun x => r * U x + s * V x) =
        fun x => r * step vs j b U x + s * step vs j b V x :=
      funext fun _ => scan_linear _ _ _ _ _ _
    rw [run, run, run, hs, ih]

/-- Adjacent blocks compose with the low block acting first. -/
theorem run_append (vs : List (Column ι)) (j : Nat) (lo hi : List (Vec ι)) (W : Table ι) :
    run vs j (lo ++ hi) W = run vs (j + lo.length) hi (run vs j lo W) := by
  induction lo generalizing j W with
  | nil => rfl
  | cons b bs ih =>
    rw [List.cons_append, run, ih, run, List.length_cons]
    rw [show (j+1) + bs.length = j + (bs.length+1) by omega]

/-- Recursively compose equally sized blocks, up to rounding. Fuel limits
the number of splits along each branch. Leaves are sequential updates. -/
def balanced (vs : List (Column ι)) : Nat → Nat → List (Vec ι) → Table ι → Table ι
  | 0, j, bs, W => run vs j bs W
  | fuel+1, j, bs, W =>
    if bs.length ≤ 1 then run vs j bs W else
      let lo := bs.take (bs.length / 2)
      let hi := bs.drop (bs.length / 2)
      balanced vs fuel (j + lo.length) hi (balanced vs fuel j lo W)

/-- The algebraic part of (4.6), as an identity of linear operators. -/
theorem balanced_eq (vs : List (Column ι)) (fuel j : Nat) (bs : List (Vec ι)) (W : Table ι) :
    balanced vs fuel j bs W = run vs j bs W := by
  induction fuel generalizing j bs W with
  | zero => rfl
  | succ fuel ih =>
    rw [balanced]
    split
    · rfl
    · simp only [ih, ← run_append, List.take_append_drop]

/-- A bound on the magnitudes in a partial column update. -/
theorem scan_bound (vs : List (Column ι)) (W : Table ι) (B : Nat)
    (h : ∀ x, (W x).natAbs ≤ B) (w : Vec ι) :
    (scan vs W w).natAbs ≤ B * 2^vs.length := by
  induction vs generalizing w with
  | nil => simpa [scan] using h w
  | cons v vs ih =>
    change (scan vs W w + eps v * scan vs W (fun i => w i - v.entry i)).natAbs ≤ _
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    have he : (eps v).natAbs = 1 := by unfold eps; split <;> decide
    rw [Int.natAbs_mul, he, Nat.one_mul, List.length_cons, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    exact Nat.add_le_add (ih _) (ih _)

/-- For a unit input, set B = 1 to obtain the 2^(Nt) bound on transition
entries for a block of t digits. -/
theorem run_bound (vs : List (Column ι)) (j : Nat) (bs : List (Vec ι)) (W : Table ι)
    (B : Nat) (h : ∀ x, (W x).natAbs ≤ B) (w : Vec ι) :
    (run vs j bs W w).natAbs ≤ B * 2^(vs.length * bs.length) := by
  induction bs generalizing j W B with
  | nil => simpa [run] using h w
  | cons b bs ih =>
    have hlen : (active j vs).length ≤ vs.length := by
      unfold active
      split
      · exact Nat.le_refl _
      · exact List.length_filter_le _ _
    have hs : ∀ c, (step vs j b W c).natAbs ≤ B * 2^vs.length :=
      fun _ => Nat.le_trans (scan_bound _ _ B h _)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hlen))
    rw [run, List.length_cons, Nat.mul_succ, Nat.add_comm (vs.length * bs.length),
      Nat.pow_add, ← Nat.mul_assoc]
    exact ih _ _ _ hs


/-! ## Agreement with the natural-number implementation in Carry.lean -/

variable {m : Nat}

/-- Extend a natural-number table by zero to all integer indices. -/
def extend (W : Carry.Table m) : Table (Fin m) :=
  fun x => if ∀ i, 0 ≤ x i then W (fun i => (x i).toNat) else 0

def embed (v : Carry.Column m) : Column (Fin m) :=
  ⟨fun i => v.coeff i, v.marked⟩

def bit (b : Carry.Vec m) (j : Nat) : Vec (Fin m) :=
  fun i => Carry.digit (b i) j

def digits (b : Carry.Vec m) (j : Nat) : List (Vec (Fin m)) :=
  (List.range j).map (bit b)

@[simp] theorem extend_cast (W : Carry.Table m) (x : Carry.Vec m) :
    extend W (fun i => x i) = W x := by
  simp [extend]

theorem update_extend (v : Carry.Column m) (W : Carry.Table m) :
    update (embed v) (extend W) = extend (Carry.update 1 v W) := by
  funext x
  by_cases h : ∀ i, 0 ≤ x i
  · have e : (∀ i, 0 ≤ x i - (v.coeff i : Int)) ↔ (∀ i, v.coeff i ≤ (x i).toNat) := by
      constructor <;> intro ha i <;> specialize ha i <;> specialize h i <;> omega
    have ht : (fun i => (x i - (v.coeff i : Int)).toNat) =
        (fun i => (x i).toNat - v.coeff i) := by
      funext i
      omega
    simp only [update, extend, Carry.update, eps, embed, Carry.Column.sign,
      h, Nat.one_mul, e, ht]
    by_cases h₁ : ∀ i, v.coeff i ≤ (x i).toNat <;> simp [h₁]
    rfl
  · have h' : ¬ (∀ i, 0 ≤ x i - (v.coeff i : Int)) := by
      intro hs
      apply h
      intro i
      specialize hs i
      omega
    simp only [extend, update, h, embed, h', ↓reduceIte, Int.mul_zero, Int.add_zero]

theorem scan_extend (vs : List (Carry.Column m)) (W : Carry.Table m) :
    scan (vs.map embed) (extend W) = extend (Carry.scan 1 vs W) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change update (embed v) (scan (vs.map embed) (extend W)) = _
    rw [ih, update_extend]
    rfl

theorem active_embed (vs : List (Carry.Column m)) (j : Nat) :
    active j (vs.map embed) = (Carry.active vs j).map embed := by
  cases j <;> simp [active, Carry.active, List.filter_map, Function.comp_def, embed]
  rw [List.filter_eq_self.mpr (by simp)]

theorem step_extend (vs : List (Carry.Column m)) (b : Carry.Vec m) (j : Nat) (W : Carry.Table m) :
    step (vs.map embed) j (bit b j) (extend W) =
      extend (fun c => Carry.scan 1 (Carry.active vs j) W (Carry.pick b j c)) := by
  funext c
  unfold step
  rw [active_embed, scan_extend]
  by_cases h : ∀ i, 0 ≤ c i
  · have he : (fun i => 2 * c i + bit b j i) =
        (fun i => (Carry.pick b j (fun r => (c r).toNat) i : Int)) := by
      funext i
      simp [bit, Carry.pick, Int.toNat_of_nonneg (h i), Int.add_comm]
    rw [he, extend_cast]
    simp [extend, h]
  · have h' : ¬ ∀ i, 0 ≤ 2 * c i + bit b j i := by
      intro hs
      apply h
      intro i
      specialize hs i
      simp only [bit, Carry.digit] at hs
      omega
    simp only [extend, h, h', ↓reduceIte]


/-- Processing the first j digits gives the carry table extended by zero.
This also shows the operator semantics agree on all intermediate carries. -/
theorem run_extend (vs : List (Carry.Column m)) (b : Carry.Vec m) (j : Nat) :
    run (vs.map embed) 0 (digits b j) (extend Carry.start) = extend (Carry.table vs b j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hd : digits b (j+1) = digits b j ++ [bit b j] := by
      simp [digits, List.range_succ]
    have hl : (digits b j).length = j := by simp [digits]
    rw [hd, run_append, hl, Nat.zero_add, ih, run, run, step_extend, Carry.table]

/-- A balanced composition from the origin computes the exact signed sum at b
for all right-hand sides fitting the chosen bit length. -/
theorem balanced_correct (vs : List (Carry.Column m)) (b : Carry.Vec m) (fuel j : Nat)
    (hb : ∀ i, b i < 2^j) :
    balanced (vs.map embed) fuel 0 (digits b j) (extend Carry.start) (fun _ => 0) =
      Carry.histogram (Carry.assignments vs j) b := by
  rw [balanced_eq, run_extend]
  exact (extend_cast (Carry.table vs b j) Carry.zero).trans (Carry.exact_count vs b j hb)

example : balanced (Carry.toy.map embed) 3 0 (digits (fun _ : Fin 1 => 5) 3)
    (extend Carry.start) (fun _ => 0) = 0 := by decide

end HookLean.Columns

