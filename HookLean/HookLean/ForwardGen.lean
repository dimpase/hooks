import HookLean.ForwardRoute

/-!
# Generating ordered requests by bounded binary arithmetic

Use the address circuit after the comparison or the shift guard.
The parity pass reads the current target column, never its position
in a tape. The specifications identify the resulting streams with
the zero-extended lookup functions on integer tables.
-/

namespace HookLean.BitModel.Index.Forward
open Carry Dense BinaryWord PlanWork

variable {W D E s m I : Nat}

/-- Lifting the old table to the temporary box, or making an
unshifted copy when the two boxes agree. -/
def padAt (W D : Nat) (w : Vec m) : Option Nat × Nat :=
  let h := inside W D w
  if h.1 then
    let j := index W D w
    (some j.1,h.2+j.2)
  else (none,h.2)

theorem padAt_spec (hd : Space W D m) (he : Space W E m) :
    Generates W s I E (padAt W D) (pad (m := m) D) := by
  intro w hw
  have hc := lookup_le (Nat.le_refl (piece W s m I)) D w
  have h := inside_result hd.digit w (fun i => Nat.lt_trans (hw i) he.digit)
  by_cases hp : ∀ i, w i < D
  · simp only [padAt, h.mpr hp, ↓reduceIte, index_result hd.pos hd.digit hd.box w hp,
      pad, ite_eq_left hp, true_and]
    omega
  · simp only [padAt, mt h.mp hp, Bool.false_eq_true, ↓reduceIte, pad, ite_eq_right hp,
      true_and]
    omega

theorem pad_spec (hd : Space W D m) (he : Space W E m) (hle : D ≤ E) (s I : Nat)
    (T : Array Int) :
    Refines (pack s) (route W s E (D^m) (padAt (m := m) W D) (pack s T))
      (Dense.store E (lookup (m := m) D T), E^m * (6 * piece W s m I)) := by
  apply route_spec he hd.box (Nat.le_refl _) (Nat.pow_le_pow_left hle _)
    (padAt_spec hd he) (pad_order he.pos hd.pos)
  intro w _
  unfold pad lookup
  split <;> simp [atRequest]

/-- An invalid shift emits no address, so its contribution is zero. -/
def shiftAt (W D : Nat) (v : BinaryColumn m) (w : Vec m) : Option Nat × Nat :=
  let h := shift W w v.decode.coeff
  if h.1.1 then
    let j := index W D (view m h.1.2)
    (some j.1,h.2+2+j.2)
  else (none,h.2+2)

theorem shiftAt_spec (hd : Space W D m) (v : BinaryColumn m) :
    Generates W s I D (shiftAt W D v) (shifted D v.decode.coeff) := by
  intro w hw
  let x : Vec m := fun i => w i - v.decode.coeff i
  have hx (i) : x i < D := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hw i)
  have u := Nat.le_refl (piece W s m I)
  have hc := lookup_le u D x
  have hg := guard_le u w v.decode.coeff
  obtain ⟨h,he⟩ := shift_result w v.decode.coeff
    (fun i => Nat.lt_trans (hw i) hd.digit) (coeff_lt hd v)
  by_cases hp : ∀ i, v.decode.coeff i ≤ w i
  · simp only [shiftAt, h.mpr hp, ↓reduceIte, he hp,
      index_result hd.pos hd.digit hd.box (fun i => w i - v.decode.coeff i) hx, shifted, ite_eq_left hp, true_and]
    unfold x at hc
    omega
  · simp only [shiftAt, mt h.mp hp, Bool.false_eq_true, ↓reduceIte,
      shifted, ite_eq_right hp, true_and]
    omega

def displaced (D : Nat) (v : Vec m) (T : Array Int) (w : Vec m) : Int :=
  if ∀ i, v i ≤ w i then lookup D T (fun i => w i-v i) else 0

theorem shift_spec (hd : Space W D m) (v : BinaryColumn m) (s I : Nat) (T : Array Int) :
    Refines (pack s) (route W s D (D^m) (shiftAt W D v) (pack s T))
      (Dense.store D (displaced D v.decode.coeff T), D^m * (6 * piece W s m I)) := by
  apply route_spec hd hd.box (Nat.le_refl _) (Nat.le_refl _)
    (shiftAt_spec hd v) (shifted_order hd.pos v.decode.coeff)
  intro w hw
  have h : ∀ i, w i - v.decode.coeff i < D :=
    fun i => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hw i)
  simp only [shifted, displaced, lookup, ite_eq_left h]
  split <;> simp [atRequest]

/-- Insert the prescribed low bits before computing the address. -/
def parityAt (W I D : Nat) (b c : Vec m) : Option Nat × Nat :=
  let xs := Array.ofFn fun i => b i + 2*c i
  let j := index W (2*D) (fun i : Fin m => xs[i.val]?.getD 0)
  (some j.1, selectCost W I m + j.2)

theorem parityAt_spec (hd : Space W (2*D) m) (b : Vec m) (hb : ∀ i, b i ≤ 1) :
    Generates W s I D (parityAt W I D b) (parity D b) := by
  intro c hc
  have he : (fun i : Fin m => b i + 2*c i) = pick b 0 c := by
    funext i
    simp [pick, digit, Nat.mod_eq_of_lt (show b i < 2 from Nat.lt_succ_of_le (hb i))]
  have u := Nat.le_refl (piece W s m I)
  have hs := select_le u
  have h := lookup_le u (2*D) (pick b 0 c)
  simp only [parityAt, Array.getElem?_ofFn, dite_eq_left (Fin.isLt _), Option.getD_some,
    Fin.eta, he, index_result hd.pos hd.digit hd.box _ (pick_lt D b 0 c hc), parity, true_and]
  change selectCost W I m + (index W (2*D) (pick b 0 c)).2 ≤ _
  omega

theorem parity_spec (hd : Space W (2*D) m) (b : Vec m) (hb : ∀ i, b i ≤ 1)
    (s I : Nat) (T : Array Int) :
    Refines (pack s) (route W s D ((2*D)^m) (parityAt W I D b) (pack s T))
      (Dense.finish D b 0 T, (2*D)^m * (6 * piece W s m I)) := by
  have hp := hd.pos
  have h : 0 < D := by omega
  apply route_spec (hd.mono h (by omega)) hd.box (Nat.pow_le_pow_left (by omega) _) (Nat.le_refl _)
    (parityAt_spec hd b hb) (parity_order h b)
  intro c hc
  simp only [parity, atRequest, Array.getElem?_toList, lookup, ite_eq_left (pick_lt D b 0 c hc)]

end HookLean.BitModel.Index.Forward
