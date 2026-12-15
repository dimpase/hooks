import HookLean.SystemPrices
import HookLean.BinaryAdd
import HookLean.TapeRead

/-!
# Refining the dense slot operations

The table is an array of fixed-width signed words, viewed as a
sequence in storage order. A successful load scans to the block by a
binary countdown. A failed bounds check transfers a zero block. A test
of the shifted address is followed by a second read only on success.
The precision is fixed throughout a scan, so the refinement statements
hold modulo the chosen word width. The width bounds on the mathematical
tables suffice when decoding an answer.
-/

namespace HookLean.BitModel.Index
open Carry Dense PlanWork BinaryWord

abbrev TableBits := Array Word

/-- The representation relation for an array of signed counts. -/
def pack (s : Nat) (T : Array Int) : TableBits := T.map (encode s)

def Refines {α β : Type} (E : α → β) (x : β × Nat) (y : α × Nat) : Prop :=
  x.1 = E y.1 ∧ x.2 ≤ y.2

variable {W D m s I U : Nat}

theorem coeff_lt (hd : Space W D m) (v : BinaryColumn m) (i : Fin m) :
    v.decode.coeff i < 2^W :=
  Nat.lt_of_le_of_lt (Nat.le_trans (by
    change v.coeff[i.val].toNat ≤ 1
    cases v.coeff[i.val] <;> decide) hd.pos) hd.digit

/-- The address is computed only after the bounds check. -/
def load (W s D : Nat) (T : TableBits) (w : Vec m) : Word × Nat :=
  let b := inside W D w
  if b.1 then
    let z := index W D w
    let y := seek W s (encode s 0) z.1 T.toList
    (y.1, b.2 + z.2 + transfer W s + y.2)
  else (encode s 0, b.2 + transfer W s)

theorem load_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (T : Array Int) (w : Vec m) (hw : ∀ i, w i < 2^W) :
    Refines (encode s) (load W s D (pack s T) w) (lookup D T w, U) := by
  have hc := lookup_le hu D w
  have hb := inside_result hd.digit w hw
  by_cases h : ∀ i, w i < D
  · have hi := Nat.lt_of_lt_of_le (address_lt D hd.pos w h) hd.box
    have hs := seek_spec s (encode s 0) (pack s T).toList hi
    have hp := word_seek_le (r := s) (encode s 0) (pack s T).toList hi
    simp only [Refines, load, hb.mpr h, ↓reduceIte, index_result hd.pos hd.digit hd.box w h,
      hs.1, Array.getElem?_toList, lookup, ite_eq_left h]
    constructor
    · simp only [pack, Array.getElem?_map, Option.getD_map]
    · exact Nat.le_trans (Nat.add_le_add_left hp _) hc
  · simp only [Refines, load, mt hb.mp h, Bool.false_eq_true, ↓reduceIte, lookup, ite_eq_right h, true_and]
    omega

/-- A single coefficient update on encoded data. The column is already
stored as an array of bits. -/
def slot (W s D : Nat) (v : BinaryColumn m) (T : TableBits) (w : Vec m) : Word × Nat :=
  let x := load W s D T w
  let z := shift W w v.decode.coeff
  if z.1.1 then
    let y := load W s D T (view m z.1.2)
    let t := if v.marked then sub x.1 y.1 else add x.1 y.1
    (t.1, z.2 + 2 + x.2 + y.2 + t.2)
  else (x.1, z.2 + 2 + x.2)

theorem slot_refines (hd : Space W D m) (hu : units W s m I ≤ U)
    (v : BinaryColumn m) (T : Array Int) (w : Vec m) (hw : ∀ i, w i < D) :
    Refines (encode s) (slot W s D v (pack s T) w) (meterCell (uniform U) D v.decode T w) := by
  have hw' (i) := Nat.lt_trans (hw i) hd.digit
  obtain ⟨hx,hcx⟩ := load_refines hd hu T w hw'
  obtain ⟨hb,hz⟩ := shift_result w v.decode.coeff hw' (coeff_lt hd v)
  have hgz := guard_le hu w v.decode.coeff
  have hg : (shift W w v.decode.coeff).2 + 2 ≤ U := by omega
  by_cases h : ∀ i, v.decode.coeff i ≤ w i
  · obtain ⟨hy,hcy⟩ := load_refines hd hu T (fun i => w i - v.decode.coeff i)
      (fun i => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hw' i))
    have ha := add_le hu
    have hs := sub_le hu
    have hm : v.decode.marked = v.marked := rfl
    cases hmark : v.marked <;>
      simp only [Refines, slot, hb.mpr h, hz h, meterCell, hm, hmark, Bool.false_eq_true,
        ite_eq_left h, ↓reduceIte, hx, hy, add_encode, sub_encode, uniform, true_and] <;> omega
  · simp only [Refines, slot, mt hb.mp h, meterCell, ite_eq_right h, Bool.false_eq_true,
      ↓reduceIte, hx, uniform, true_and]
    omega

/-- A unit vector at an arbitrary state. Equality is checked by comparing
coordinates in both directions. The all-zero and unit words are constants. -/
def basis (W s : Nat) (u w : Vec m) : Word × Nat :=
  let a := shift W w u
  let b := shift W u w
  (if a.1.1 && b.1.1 then encode s 1 else encode s 0, a.2+b.2+2)

theorem basis_refines (hu : units W s m I ≤ U) (u w : Vec m)
    (hu' : ∀ i, u i < 2^W) (hw : ∀ i, w i < 2^W) :
    Refines (encode s) (basis W s u w) (Products.unitAt u w, U) := by
  refine ⟨?_,guard_le hu w u⟩
  have he : (∀ i, u i ≤ w i) ∧ (∀ i, w i ≤ u i) ↔ (∀ i, w i = u i) :=
    ⟨fun h i => Nat.le_antisymm (h.2 i) (h.1 i),
     fun h => ⟨fun i => Nat.le_of_eq (h i).symm, fun i => Nat.le_of_eq (h i)⟩⟩
  simp only [basis, Products.unitAt, Bool.and_eq_true, (shift_result w u hw hu').1,
    (shift_result u w hu' hw).1, he]
  split <;> rfl

/-- One pass of moving selected bits into position, then a sequential read. -/
def pickSlot (W s I D : Nat) (b : Vec m) (T : TableBits) (c : Vec m) : Word × Nat :=
  let xs := Array.ofFn fun i => b i + 2*c i
  let t := load W s (2*D) T (fun i : Fin m => xs[i.val]?.getD 0)
  (t.1, selectCost W I m + t.2)

theorem pickSlot_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (b : Vec m) (hb : ∀ i, b i ≤ 1) (T : Array Int) (c : Vec m) (hc : ∀ i, c i < D) :
    Refines (encode s) (pickSlot W s I D b (pack s T) c) (lookup (2*D) T (pick b 0 c), U+U) := by
  have he : (fun i : Fin m => b i + 2*c i) = pick b 0 c := by
    funext i
    simp [pick, digit, Nat.mod_eq_of_lt (show b i < 2 from Nat.lt_succ_of_le (hb i))]
  have hp (i) := Nat.lt_trans (pick_lt D b 0 c hc i) hd.digit
  obtain ⟨hl,hc'⟩ := load_refines hd hu T _ hp
  simp only [Refines, pickSlot, Array.getElem?_ofFn, dite_eq_left (Fin.isLt _),
    Option.getD_some, Fin.eta, he]
  exact ⟨hl,Nat.add_le_add (select_le hu) hc'⟩

end HookLean.BitModel.Index
