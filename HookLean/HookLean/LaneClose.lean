import HookLean.LaneClip

/-!
# Early parity checks

Once the last column touching a row has been processed, that row
cannot change before extraction. The remaining columns are summarised
by their row sums. A positive initial entry reserves a row with
variable parity when computing a shared hook prefix.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat} {b r x t : Vec m} {j : Nat}

def Needed (t : Vec m) (j : Nat) (r x : Vec m) : Prop :=
  ∀ i, r i = 0 → x i % 2 = digit (t i) j

def closing (r : Vec m) (v : Column m) : Vec m :=
  fun i => if r i = 0 ∧ v.coeff i ≠ 0 then 1 else 0

theorem small {x : Vec m} (h : ∀ i, x i < 2) (b : Vec m) : Fits b x := by
  intro i
  have := flag_gt (b i)
  have := flag_lt (b i)
  have := h i
  omega

theorem needed_mask (v : Column m) (hx : Inside b x) (h : Needed t j r x) :
    pack b x &&& pack b (closing r v) =
      digitWord b t j &&& pack b (closing r v) := by
  have hc : Fits b (closing r v) := small (fun i => by unfold closing; split <;> decide) b
  have hd : Fits b (fun i => digit (t i) j) := small (fun _ => Nat.mod_lt _ (by decide)) b
  rw [digitWord, pack_and (fits hx) hc, pack_and hd hc]
  apply congrArg (pack b)
  funext i
  unfold closing
  split
  · next hi =>
    rw [Nat.and_one_is_mod, Nat.and_one_is_mod, h i hi.1]
    simp only [digit, Nat.mod_mod]
  · simp

def checkRows (mask d : Nat) (T : States b) : States b :=
  if mask = 0 then T
  else
    let y := d &&& mask
    T.filter fun k _ => k.val &&& mask == y

theorem checkRows_value (v : Column m) (hx : Inside b x) (h : Needed t j r x)
    (T : States b) :
    (checkRows (pack b (closing r v)) (digitWord b t j) T).getD (key x hx) 0 =
      T.getD (key x hx) 0 := by
  unfold checkRows
  split
  · rfl
  · rw [HashMap.getD_filter, HashMap.getD_eq_getD_getElem?]
    have he : (key x hx).val &&& pack b (closing r v) =
      digitWord b t j &&& pack b (closing r v) := needed_mask _ hx h
    simp only [HashMap.getKey_eq, he, beq_self_eq_true]
    cases T[key x hx]? <;> rfl

def before (r : Vec m) (v : Column m) := Vector.ofFn fun i => r i + v.coeff i

theorem before_needed (v : Column m) (h : Needed t j r x) :
    Needed t j (before r v).get x ∧
    Needed t j (before r v).get (fun i => x i - v.coeff i) := by
  rw [before, materialize]
  constructor
  · intro i hi
    exact h _ (Nat.eq_zero_of_add_eq_zero_right hi)
  · intro i hi
    simp only [Nat.eq_zero_of_add_eq_zero_left hi, Nat.sub_zero]
    exact h _ (Nat.eq_zero_of_add_eq_zero_right hi)

variable {cap : Vec m}

/-- One instruction per variable. Its mask checks the newly finished
rows after both choices for the current bit have been included. -/
structure Instruction (b : Vec m) where
  inc : Option (Increment b)
  sign : Int
  mask : Nat

def program (hc : Inside b cap) : List (Column m) → Vec m → List (Instruction b)
  | [], _ => []
  | v :: vs, r =>
    ⟨prepare hc v, v.sign, pack b (closing r v)⟩ :: program hc vs (before r v).get

def columns (ops : List (Instruction b)) (d : Nat) (T : States b) : States b :=
  ops.foldr (fun p U => checkRows p.mask d (step p.inc p.sign U)) T

theorem columns_agree {T : States b} {W : Table m} (hc : Inside b cap)
    (t : Vec m) (j : Nat) (A : List (Column m)) (r : Vec m)
    (h : Agrees cap T W) :
    ∀ x, Inside cap x → Needed t j r x → ∀ hx : Inside b x,
    (columns (program hc A r) (digitWord b t j) T).getD (key x hx) 0 = scan 1 A W x := by
  induction A generalizing r with
  | nil => exact fun x hw _ => h x hw
  | cons v vs ih =>
    intro w hw hn hb
    rw [program, columns, List.foldr_cons, checkRows_value v hb hn]
    exact step_agrees hc v _ (ih _) hw hb (before_needed v hn).1 (before_needed v hn).2

theorem pick_needed (t w r : Vec m) (j : Nat) : Needed t j r (pick t j w) := by
  intro i _
  simp only [pick, Nat.add_mul_mod_self_left, digit, Nat.mod_mod]

end HookLean.Sparse.Lanes
