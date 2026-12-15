import HookLean.SystemStore
import HookLean.PackedBitTables

/-!
# The complete binary vector scan

The targets are read from the indexed bit buffer. Only the chosen bit
of each coordinate is used. The same finishing primitive accepts a
vector of selected bits, which also allows one bit to be replaced in
each child of the hook tree.
-/

namespace HookLean.BitModel.Index
open Dense Carry PlanWork BinaryWord

variable {W s m I U D : Nat}

theorem read_le (T : Packed.Bits.Buffer) (j : Nat) (i : Fin m) : Packed.Bits.read T j i ≤ 1 :=
  Bool.toNat_le _

/-- The actual list of descriptors active at this step. -/
def enabled (A : List (BinaryColumn m)) (j : Nat) :=
  let first := j == 0
  A.filter fun v => first || !v.marked

theorem enabled_eq (A : List (BinaryColumn m)) (j : Nat) :
    (enabled A j).map BinaryColumn.decode = active (A.map BinaryColumn.decode) j := by
  rw [active, List.filter_map]
  rfl

/-- Space for the digit counter, the zero test and the loop control. -/
def control (W I : Nat) : Nat := 2*W + 4*I + 8

theorem control_le (hu : units W s m I ≤ U) : control W I ≤ U := by
  unfold units at hu
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at hu
  unfold control
  omega

def step (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer)
    (j : Nat) (X : TableBits) : TableBits × Nat :=
  let temp := prepare W s D (enabled A j) X
  let out := pickTable W s I D (Packed.Bits.read (m := m) T j) temp.1
  (out.1, temp.2 + out.2 + A.length * transfer W s + control W I)

theorem step_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (j : Nat) (X : Array Int) :
    Refines (pack s) (step W s I D A T j (pack s X))
      (Packed.meterPick (uniform U) D (A.map BinaryColumn.decode) (Packed.Bits.read T j) j X) := by
  have h := prepare_refines hd hu (enabled A j) X
  rw [enabled_eq] at h
  have hp := pickTable_refines hd hu _ (read_le T j)
    (meterPrepare (uniform U) D (active (A.map BinaryColumn.decode) j) X).1
  simp only [step, Packed.meterPick, h.1, List.length_map]
  exact ⟨hp.1, Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2 hp.2)
    (Nat.mul_le_mul_left _ (transfer_le hu))) (control_le hu)⟩

def scanDigits (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) :
    Nat → TableBits × Nat
  | 0 => initial W s D (zero : Vec m)
  | j+1 =>
    let x := scanDigits W s I D A T j
    let y := step W s I D A T j x.1
    (y.1, x.2 + y.2)

theorem scanDigits_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (L : Nat) :
    Refines (pack s) (scanDigits W s I D A T L)
      (Packed.Bits.scanDigits (uniform U) D (A.map BinaryColumn.decode) T L) := by
  induction L with
  | zero => exact initial_refines hd.half hu _ (fun _ => Nat.two_pow_pos W)
  | succ j ih =>
    simp only [scanDigits, Packed.Bits.scanDigits, ih.1]
    have h := step_refines hd hu A T j
      (Packed.Bits.scanDigits (uniform U) D (A.map BinaryColumn.decode) T j).1
    exact ⟨h.1, Nat.add_le_add ih.2 h.2⟩

def entry (s : Nat) (X : TableBits) : Word := X[0]?.getD (encode s 0)

theorem entry_pack (s : Nat) (T : Array Int) : entry s (pack s T) = encode s (zeroEntry T) := by
  simp only [entry, pack, Array.getElem?_map, Option.getD_map, zeroEntry]

def scanValue (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (L : Nat) :
    Word × Nat :=
  let x := scanDigits W s I D A T L
  (entry s x.1, x.2 + transfer W s)

theorem scanValue_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (L : Nat) :
    Refines (encode s) (scanValue W s I D A T L)
      (Packed.Bits.scanValue (uniform U) D (A.map BinaryColumn.decode) T L) := by
  have h := scanDigits_refines hd hu A T L
  simp only [scanValue, Packed.Bits.scanValue, h.1]
  exact ⟨entry_pack .., Nat.add_le_add h.2 (transfer_le hu)⟩

end HookLean.BitModel.Index
