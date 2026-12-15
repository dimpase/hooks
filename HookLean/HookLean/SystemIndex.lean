import HookLean.SystemArithmetic
import HookLean.System

/-!
# Address conversion and state arithmetic

Decode an address by successive binary divisions by the radix, taking
the remainder first. In the opposite direction a bounds scan precedes
Horner evaluation. The guard and vector subtraction share a single
pass of binary subtractions.

Temporary vectors are written sequentially. A charge of `4*W+6` per
coordinate covers reading the index, moving the result into an array,
advancing the scan and handling the control bits. Data are `W`-bit words.
-/

namespace HookLean.BitModel.Index
open Dense Carry

variable {W D m : Nat}

/-- Indexed view of the digits after materializing a vector. -/
def view (m : Nat) (xs : List Nat) : Vec m :=
  let a := xs.toArray
  fun i => a[i.val]?.getD 0

theorem view_cons (x : Nat) (xs : List Nat) :
    view (m+1) (x::xs) = Fin.cases x (view m xs) := by
  funext i
  cases i using Fin.cases <;> simp [view]

/-- The coordinate list in ascending order of significance. -/
def digits (W D : Nat) : Nat → Nat → List Nat × Nat
  | 0, _ => ([],1)
  | m+1, q =>
    let z := divide W D W q
    let t := digits W D m z.1.1
    (z.1.2 :: t.1, t.2 + z.2 + (4*W+6))

theorem digits_cost (W D m q : Nat) :
    (digits W D m q).2 = m*(W*(18*W+8)+1 + (4*W+6)) + 1 := by
  induction m generalizing q with
  | zero => simp [digits]
  | succ m ih => simp only [digits, ih, divide_cost, Nat.succ_mul]; omega

theorem digits_result (hd : 0 < D) (hD : D < 2^W) (m : Nat) {q : Nat} (hq : q < 2^W) :
    view m (digits W D m q).1 = Products.unpack D m q := by
  induction m generalizing q with
  | zero => exact funext fun i => Fin.elim0 i
  | succ m ih =>
    simp only [digits, divide_result hd hD (Nat.le_refl W) hq, view_cons, Products.unpack,
      ih (Nat.lt_of_le_of_lt (Nat.div_le_self q D) hq)]

def state (W D : Nat) (i : Fin (D^m)) : Vec m × Nat :=
  let z := digits W D m i.val
  (view m z.1, z.2)

theorem state_result (hd : 0 < D) (hD : D < 2^W) (hbox : D^m ≤ 2^W) (i : Fin (D^m)) :
    (state W D i).1 = Products.box D m i :=
  digits_result hd hD m (Nat.lt_of_lt_of_le i.isLt hbox)

/-- Ripple-borrow comparison for all coordinates. -/
def inside (W D : Nat) : {m : Nat} → Vec m → Bool × Nat
  | 0, _ => (true,1)
  | _+1, w =>
    let b := minus W (w 0) D false
    let t := inside W D (fun i => w i.succ)
    (b.1.2 && t.1, t.2 + b.2 + (4*W+6))

theorem inside_cost (W D : Nat) (w : Vec m) :
    (inside W D w).2 = m*(12*W+1+(4*W+6))+1 := by
  induction m with
  | zero => simp [inside]
  | succ m ih => simp only [inside, ih, minus_cost, Nat.succ_mul]; omega

theorem inside_result (hD : D < 2^W) (w : Vec m) (hw : ∀ i, w i < 2^W) :
    (inside W D w).1 = true ↔ ∀ i, w i < D := by
  induction m with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ m ih =>
    simp only [inside, Bool.and_eq_true, (minus_result (hw 0) hD).1, decide_eq_true_eq,
      ih (fun i => w i.succ) (fun i => hw i.succ)]
    exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun i => h i.succ⟩⟩

/-- Compute a base-`D` address on the successful branch of the bounds check. -/
def index (W D : Nat) : {m : Nat} → Vec m → Nat × Nat
  | 0, _ => (0,1)
  | _+1, w =>
    let t := index W D (fun i => w i.succ)
    let p := times W W D t.1
    let z := plus W (w 0) p.1 false
    (z.1, t.2 + p.2 + z.2 + (4*W+6))

theorem index_cost (W D : Nat) (w : Vec m) :
    (index W D w).2 = m*(W*(12*W+6)+1 + (10*W+1) + (4*W+6))+1 := by
  induction m with
  | zero => simp [index]
  | succ m ih => simp only [index, ih, times_cost, plus_cost, Nat.succ_mul]; omega

theorem index_result (hd : 0 < D) (hD : D < 2^W) (hbox : D^m ≤ 2^W)
    (w : Vec m) (hw : ∀ i, w i < D) : (index W D w).1 = address D w := by
  induction m with
  | zero => rfl
  | succ m ih =>
    let t : Vec m := fun i => w i.succ
    have ht : ∀ i, t i < D := fun i => hw i.succ
    have hb : D^m ≤ 2^W := Nat.le_trans (Nat.pow_le_pow_right hd (Nat.le_succ m)) hbox
    have ha := Nat.lt_of_lt_of_le (address_lt D hd t ht) hb
    have hp : D * address D t < 2^W := by
      have h := Nat.lt_of_lt_of_le (address_lt D hd w hw) hbox
      rw [address] at h
      unfold t
      omega
    rw [index]
    dsimp only
    rw [ih hb t ht, times_result hD ha hp, plus_eq (Nat.lt_trans (hw 0) hD) hp]
    rfl

/-- Compute the guard and every shifted coordinate together. -/
def shift (W : Nat) : {m : Nat} → Vec m → Vec m → (Bool × List Nat) × Nat
  | 0, _, _ => ((true,[]),1)
  | _+1, x, y =>
    let z := minus W (x 0) (y 0) false
    let t := shift W (fun i => x i.succ) (fun i => y i.succ)
    ((!z.1.2 && t.1.1, z.1.1 :: t.1.2), t.2 + z.2 + (4*W+6))

theorem shift_cost (W : Nat) (x y : Vec m) :
    (shift W x y).2 = m*(12*W+1+(4*W+6))+1 := by
  induction m with
  | zero => simp [shift]
  | succ m ih => simp only [shift, ih, minus_cost, Nat.succ_mul]; omega

theorem shift_result (x y : Vec m) (hx : ∀ i, x i < 2^W) (hy : ∀ i, y i < 2^W) :
    ((shift W x y).1.1 = true ↔ ∀ i, y i ≤ x i) ∧
    ((∀ i, y i ≤ x i) → view m (shift W x y).1.2 = fun i => x i - y i) := by
  induction m with
  | zero => exact ⟨⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩, fun _ => funext fun i => Fin.elim0 i⟩
  | succ m ih =>
    have h := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => hx i.succ) (fun i => hy i.succ)
    have hz := minus_result (hx 0) (hy 0)
    constructor
    · simp only [shift, Bool.and_eq_true, hz.1, h.1, Bool.not_eq_true', decide_eq_false_iff_not,
        Nat.not_lt]
      exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun i => h i.succ⟩⟩
    · intro he
      simp only [shift, view_cons, hz.2 (he 0), h.2 (fun i => he i.succ)]
      funext i
      cases i using Fin.cases <;> rfl

end HookLean.BitModel.Index
