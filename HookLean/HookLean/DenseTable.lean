import HookLean.Products

/-!
# Stored tables for the signed carry recurrence

A state with `m` coordinates in `[0,D)` has a base-`D` address in an
array of `D^m` integers. A lookup returns zero outside the box. Each
column update writes the whole next array using the previous array.
-/

namespace HookLean.Dense

open Carry

variable {m : Nat}

/-- The first coordinate is the least significant digit. -/
def address (D : Nat) : {m : Nat} → Vec m → Nat
  | 0, _ => 0
  | _+1, w => w 0 + D * address D (fun i => w i.succ)

theorem address_box (D : Nat) (hd : 0 < D) (i : Fin (D^m)) :
    address D (Products.box D m i) = i.val := by
  induction m with
  | zero =>
    have hi : i.val < 1 := i.isLt
    rw [address]
    omega
  | succ m ih =>
    have hq : i.val / D < D^m := (Nat.div_lt_iff_lt_mul hd).mpr
      (by rw [← Nat.pow_succ]; exact i.isLt)
    have h := ih ⟨i.val / D, hq⟩
    simp only [Products.box] at h ⊢
    rw [Products.unpack, address]
    simp only [Fin.cases_zero, Fin.cases_succ, h, Nat.mod_add_div]

theorem box_lt (D : Nat) (hd : 0 < D) (i : Fin (D^m)) (k : Fin m) :
    Products.box D m i k < D := by
  have hu (l q : Nat) (r : Fin l) : Products.unpack D l q r < D := by
    induction l generalizing q with
    | zero => exact Fin.elim0 r
    | succ l ih =>
      cases r using Fin.cases with
      | zero => simpa [Products.unpack] using Nat.mod_lt q hd
      | succ r => simpa [Products.unpack] using ih (q / D) r
  exact hu m i.val k

/-- Materialize every entry in a single array, in increasing address order. -/
def store (D : Nat) (W : Table m) : Array Int :=
  Array.ofFn fun i => W (Products.box D m i)

@[simp] theorem store_size (D : Nat) (W : Table m) : (store D W).size = D^m :=
  Array.size_ofFn

theorem store_congr {D : Nat} (hd : 0 < D) {W Z : Table m}
    (h : ∀ w, (∀ i, w i < D) → W w = Z w) : store D W = store D Z := by
  exact congrArg Array.ofFn (funext fun i => h (Products.box D m i) (box_lt D hd i))

/-- Checked random access, extending the array by zero outside the state box. -/
def lookup (D : Nat) (T : Array Int) (w : Vec m) : Int :=
  if ∀ i, w i < D then T[address D w]?.getD 0 else 0

theorem lookup_store (D : Nat) (hd : 0 < D) (W : Table m) (w : Vec m)
    (hw : ∀ i, w i < D) : lookup D (store D W) w = W w := by
  obtain ⟨i, rfl⟩ := Products.box_cover D m hd w hw
  rw [lookup, ite_eq_left hw, address_box D hd, store, Array.getElem?_ofFn,
    dite_eq_left i.isLt]
  rfl

/-- A table supported in the carry box is recovered everywhere. -/
theorem lookup_supported (D : Nat) (hd : 0 < D) (W : Table m)
    (h : ∀ w, W w ≠ 0 → ∀ i, w i < D) : lookup D (store D W) = W := by
  funext w
  by_cases hw : ∀ i, w i < D
  · exact lookup_store D hd W w hw
  · rw [lookup, ite_eq_right hw]
    by_cases hz : W w = 0
    · exact hz.symm
    · exact False.elim (hw (h w hz))

/-- One update at one state. Branching on the column sign uses only
addition or subtraction of stored integers. -/
def cell (D : Nat) (v : Column m) (T : Array Int) (w : Vec m) : Int :=
  let x := lookup D T w
  if ∀ i, v.coeff i ≤ w i then
    let y := lookup D T (fun i => w i - v.coeff i)
    if v.marked then x - y else x + y
  else x

def update (D : Nat) (v : Column m) (T : Array Int) : Array Int :=
  store D (cell D v T)

/-- Materialize a fresh array after every active column. -/
def scan (D : Nat) (vs : List (Column m)) (T : Array Int) : Array Int :=
  vs.foldr (update D) T

theorem cell_store (D : Nat) (hd : 0 < D) (v : Column m) (W : Table m)
    (w : Vec m) (hw : ∀ i, w i < D) :
    cell D v (store D W) w = Carry.update 1 v W w := by
  have hp : ∀ i, w i - v.coeff i < D :=
    fun i => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hw i)
  simp only [cell, Carry.update, Nat.one_mul, lookup_store D hd W w hw,
    lookup_store D hd W _ hp]
  split
  · cases h : v.marked <;> simp [Column.sign, h, Int.sub_eq_add_neg]
  · simp

theorem update_store (D : Nat) (hd : 0 < D) (v : Column m) (W : Table m) :
    update D v (store D W) = store D (Carry.update 1 v W) :=
  store_congr hd (cell_store D hd v W)

theorem scan_store (D : Nat) (hd : 0 < D) (vs : List (Column m)) (W : Table m) :
    scan D vs (store D W) = store D (Carry.scan 1 vs W) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change update D v (scan D vs (store D W)) = _
    rw [ih, update_store D hd]
    rfl

end HookLean.Dense
