import HookLean.DensePaired

/-!
# Sizes of the arrays and widths of their signed entries

Each stored carry has `D^m` entries. Each intermediate scan has `(2*D)^m`
entries, even halfway through a digit. The bounds on values below apply
to the actual arrays, before or after any update, without first passing
to the final zero-carry count.
-/

namespace HookLean.Dense
open Carry

variable {m : Nat}

theorem address_lt (D : Nat) (hd : 0 < D) (w : Vec m) (hw : ∀ i, w i < D) :
    address D w < D^m := by
  obtain ⟨i, rfl⟩ := Products.box_cover D m hd w hw
  rw [address_box D hd]
  exact i.isLt

@[simp] theorem update_size (D : Nat) (v : Column m) (T : Array Int) :
    (update D v T).size = D^m := store_size _ _

theorem scan_size (D : Nat) (vs : List (Column m)) (T : Array Int) (h : T.size = D^m) :
    (scan D vs T).size = D^m := by
  cases vs with
  | nil => exact h
  | cons v vs => exact update_size D v (scan D vs T)

@[simp] theorem prepare_size (D : Nat) (vs : List (Column m)) (T : Array Int) :
    (prepare D vs T).size = (2*D)^m :=
  scan_size _ _ _ (store_size _ _)

@[simp] theorem finish_size (D : Nat) (b : Vec m) (j : Nat) (T : Array Int) :
    (finish D b j T).size = D^m := store_size _ _

@[simp] theorem table_size (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat) :
    (table D A b j).size = D^m := by cases j <;> simp [table]

@[simp] theorem nodes_length (D : Nat) (A : List (Column m)) (b : Vec m) (r : Fin m) (j : Nat) :
    (nodes D A b r j).length = 2^j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [nodes, ih, Nat.pow_succ, Nat.mul_two]

@[simp] theorem allLegs_length (D : Nat) (A : List (Column m)) (b : Vec m)
    (r : Fin m) (j n : Nat) :
    (allLegs D A b r j n).length = min n (2^j) := by simp [allLegs]

theorem log_capacity (n : Nat) : n ≤ 2^(n.log2+1) := by
  by_cases h : n = 0
  · simp [h]
  · exact Nat.le_of_lt ((Nat.log2_lt h).mp (Nat.lt_succ_self _))

@[simp] theorem hooks_length (k : Nat) (a b : Paired.Axis) (n : Nat) :
    (hooks k a b n).length = n := by
  simp [hooks, Nat.min_eq_left (log_capacity n)]

@[simp] theorem batch_length (k : Nat) (ps : List Paired.PlanPair) (n : Nat) :
    (batch k ps n).length = n := by
  induction ps with
  | nil => simp [batch]
  | cons p ps ih =>
    change (addRow k n p (batch k ps n)).length = n
    simp [addRow, ih]

@[simp] theorem allHooks_length (k : Nat) (a b : Paired.Axis) (n : Nat) :
    (allHooks k a b n).length = n := batch_length ..

/-- A bound on every stored integer. -/
def Bounded (B : Nat) (T : Array Int) : Prop :=
  ∀ i (hi : i < T.size), T[i].natAbs ≤ B

variable {B : Nat} {T : Array Int}

theorem Bounded.mono {B' : Nat} (h : Bounded B T) (h' : B ≤ B') : Bounded B' T :=
  fun i hi => Nat.le_trans (h i hi) h'

theorem store_bound (D : Nat) (W : Table m) (h : ∀ w, (W w).natAbs ≤ B) :
    Bounded B (store D W) := by
  unfold store
  intro i hi
  rw [Array.getElem_ofFn]
  exact h _

theorem read_bound (h : Bounded B T) (i : Nat) : (T[i]?.getD 0).natAbs ≤ B := by
  by_cases hi : i < T.size
  · rw [Array.getElem?_eq_getElem hi]
    exact h i hi
  · rw [Array.getElem?_eq_none (by omega)]
    exact Nat.zero_le _

theorem lookup_bound (h : Bounded B T) (D : Nat) (w : Vec m) :
    (lookup D T w).natAbs ≤ B := by
  unfold lookup
  split
  · exact read_bound h _
  · exact Nat.zero_le _

theorem cell_bound (h : Bounded B T) (D : Nat) (v : Column m) (w : Vec m) :
    (cell D v T w).natAbs ≤ B*2 := by
  have hx := lookup_bound h D w
  have hy := lookup_bound h D (fun i => w i - v.coeff i)
  rw [Nat.mul_two]
  simp only [cell]
  split
  · split
    · exact Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add hx hy)
    · exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add hx hy)
  · exact Nat.le_trans hx (Nat.le_add_right _ _)

theorem update_bound (h : Bounded B T) (D : Nat) (v : Column m) :
    Bounded (B*2) (update D v T) :=
  store_bound _ _ (cell_bound h D v)

theorem scan_bound (h : Bounded B T) (D : Nat) (vs : List (Column m)) :
    Bounded (B*2^vs.length) (scan D vs T) := by
  induction vs with
  | nil => rw [List.length_nil, Nat.pow_zero, Nat.mul_one]; exact h
  | cons v vs ih =>
    rw [List.length_cons, Nat.pow_succ, ← Nat.mul_assoc]
    exact update_bound ih D v

theorem prepare_bound (h : Bounded B T) (D : Nat) (vs : List (Column m)) :
    Bounded (B*2^vs.length) (prepare D vs T) :=
  scan_bound (store_bound _ _ (lookup_bound h D)) _ _

theorem finish_bound (h : Bounded B T) (D : Nat) (b : Vec m) (j : Nat) :
    Bounded B (finish D b j T) :=
  store_bound _ _ (fun _ => lookup_bound h _ _)

theorem table_bound (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat) :
    Bounded (2^(A.length*j)) (table D A b j) := by
  induction j with
  | zero =>
    rw [table, Nat.mul_zero, Nat.pow_zero]
    apply store_bound
    intro w
    unfold start
    split <;> decide
  | succ j ih =>
    rw [table, Nat.mul_succ, Nat.pow_add]
    exact finish_bound ((prepare_bound ih D (active A j)).mono
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ A)))) _ _ _

/-- At any point in the scan, including after the entire active list,
the magnitude has at most one more digit's worth of choices. -/
theorem partial_bound (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat)
    (vs : List (Column m)) (hv : vs.length ≤ A.length) :
    Bounded (2^(A.length*(j+1))) (prepare D vs (table D A b j)) := by
  rw [Nat.mul_succ, Nat.pow_add]
  exact (prepare_bound (table_bound D A b j) D vs).mono
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hv))

/-- Signed storage uses one sign bit in addition to the magnitude bits. -/
def signedBits (x : Int) : Nat := x.natAbs.log2 + 2

theorem bits_le {x : Int} {q : Nat} (h : x.natAbs ≤ 2^q) : signedBits x ≤ q + 2 := by
  unfold signedBits
  by_cases hx : x.natAbs = 0
  · simp [hx]
  have := (Nat.log2_lt hx).mpr
    (Nat.lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self q)))
  omega

theorem table_bits (D : Nat) (A : List (Column m)) (b : Vec m) (j i : Nat)
    (hi : i < (table D A b j).size) :
    signedBits (table D A b j)[i] ≤ A.length*j+2 :=
  bits_le (table_bound D A b j i hi)

theorem partial_bits (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat)
    (vs : List (Column m)) (hv : vs <:+ active A j) (i : Nat)
    (hi : i < (prepare D vs (table D A b j)).size) :
    signedBits (prepare D vs (table D A b j))[i] ≤ A.length*(j+1)+2 :=
  bits_le (partial_bound D A b j vs
    (Nat.le_trans hv.length_le (List.length_filter_le _ A)) i hi)

/-- Every node of the hook tree is a complete stored table with the
corresponding signed width bound. -/
theorem node_bound (D : Nat) (hd : 0 < D) (A : List (Column m))
    (hr : ∀ i, rowSum A i ≤ D) (b : Vec m) (r : Fin m) (j : Nat)
    {p : StoredNode} (hp : p ∈ nodes D A b r j) :
    p.2.size = D^m ∧ Bounded (2^(A.length*j)) p.2 := by
  rw [nodes_correct D hd A hr] at hp
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hp
  exact ⟨table_size ..,table_bound D A (leg b r t) j⟩

theorem value_bound (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat) :
    (value D A b j).natAbs ≤ 2^(A.length*j) := read_bound (table_bound D A b j) 0

end HookLean.Dense
