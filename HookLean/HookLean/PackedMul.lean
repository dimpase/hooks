import HookLean.BinaryMultiply
import HookLean.TapeRead
import HookLean.PackedProduct

/-!
# Matrix multiplication on fixed-width binary words

The columns are stored consecutively. Each summand reads two entries
by sequential scans, sign-extends them and runs the multiplier. The partial
sum uses the verified ripple adder. The charge is accumulated from
the individual calls, then bounded by the cube of the dimension times
a per-summand cost.
-/

namespace HookLean.BinaryWord
open Products TreeWork

abbrev Matrix := Array (Array Word)

variable {q : Nat} {f : Multiplier} {price : Nat → Nat}

def store (s : Nat) (A : Mat q) : Matrix :=
  Array.ofFn fun j => Array.ofFn fun i => encode s (A i j)

def get (M : Matrix) (i j : Fin q) : Word :=
  ((M[j.val]?.getD #[])[i.val]?).getD []

@[simp] theorem get_store (s : Nat) (A : Mat q) (i j : Fin q) :
    get (store s A) i j = encode s (A i j) := by
  simp only [get, store, Array.getElem?_ofFn, dite_eq_left j.isLt, dite_eq_left i.isLt,
    Option.getD_some]

open BitModel.Index

/-- Find the column and then the word within it. Both scans restart
at the beginning. The width is used only for the charge. -/
def readMatrix (s : Nat) (M : Matrix) (i j : Fin q) : Word × Nat :=
  let col := seek (bits q) (q*s) #[] j.val M.toList
  let row := seek (bits q) s [] i.val col.1.toList
  (row.1,col.2+row.2)

theorem readMatrix_eq (s : Nat) (M : Matrix) (i j : Fin q) :
    (readMatrix s M i j).1 = get M i j := by
  simp only [readMatrix, (seek_spec _ _ _ (index_width i)).1,
    (seek_spec _ _ _ (index_width j)).1, Array.getElem?_toList, get]

theorem readMatrix_le {W s a : Nat} (hq : q ≤ 2^W) (ha : a ≤ s)
    (M : Matrix) (i j : Fin q) :
    (readMatrix a M i j).2 ≤ 2*(passCost W*(s+1)) := by
  rw [readMatrix, Nat.two_mul]
  have hi := Nat.lt_of_lt_of_le i.isLt hq
  have hj := Nat.lt_of_lt_of_le j.isLt hq
  exact Nat.add_le_add
    (seek_le _ _ (index_width j) (length_width hq) hj (Nat.mul_le_mul hq ha))
    (seek_le _ _ (index_width i) (length_width hq) hi (Nat.le_trans ha
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos W))))

/-- Tabulation without repeating a call when reading its two fields. -/
def tabulate {α : Type} (F : Fin q → α × Nat) : Array α × Nat :=
  let cells := Array.ofFn F
  (cells.map Prod.fst, (cells.toList.map Prod.snd).sum)

theorem tabulate_first {α : Type} (F : Fin q → α × Nat) :
    (tabulate F).1 = Array.ofFn fun i => (F i).1 := by
  simp only [tabulate,Array.map_ofFn, Function.comp_def]

theorem tabulate_le {α : Type} (F : Fin q → α × Nat) (B : Nat)
    (h : ∀ i, (F i).2 ≤ B) : (tabulate F).2 ≤ q * B := by
  rw [tabulate]
  simp only [Array.toList_ofFn]
  apply Nat.le_trans (Dense.sum_map_le _ _ B ?_)
  · simp only [List.length_ofFn, Nat.le_refl]
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact h i

/-- The children have widths a and b. Zeroing the initial buffer
costs s bit writes. The term U*s covers both sequential reads, sign
extension and local data movement at precision s. -/
def dotBits (mul : Multiplier) (U s a b : Nat) (v w : Fin q → Word) :
    List (Fin q) → Word × Nat
  | [] => (List.replicate s false, s)
  | i::is =>
    let x := extend (s-a) (v i)
    let y := extend (s-b) (w i)
    let p := mul s x y
    let r := dotBits mul U s a b v w is
    let z := add p.1 r.1
    (z.1,r.2 + (p.2 + (z.2 + U*s)))

theorem dotBits_spec (hf : Contract f price) (U s a b : Nat)
    (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s)
    (v w : Products.Vec q)
    (hv : ∀ i, bits (v i).natAbs + 1 ≤ a) (hw : ∀ i, bits (w i).natAbs + 1 ≤ b)
    (is : List (Fin q)) :
    let z := dotBits f U s a b (fun i => encode a (v i)) (fun i => encode b (w i)) is
    z.1 = encode s (is.map fun i => v i * w i).sum ∧
      z.2 ≤ s + is.length * (price s + (10+U)*s) := by
  induction is with
  | nil => simp [dotBits,encode_zero]
  | cons i is ih =>
    obtain ⟨he,hc⟩ := ih
    obtain ⟨hp,hu⟩ := hf s hs (v i) (w i)
    simp only [dotBits, extend_encode (hv i), extend_encode (hw i), Nat.add_sub_of_le ha,
      Nat.add_sub_of_le hb, he, hp, add_encode, List.map_cons, List.sum_cons, List.length_cons,
      true_and]
    rw [Nat.succ_mul is.length, Nat.add_mul 10] at *
    omega

/-- Evaluate every entry in column-major order. -/
def matBits (mul : Multiplier) (q U s a b : Nat) (A B : Matrix) : Matrix × Nat :=
  tabulate fun j : Fin q => tabulate fun i : Fin q =>
    dotBits mul U s a b (fun k => (readMatrix a A i k).1)
      (fun k => (readMatrix b B k j).1) (List.finRange q)

def Bounded (a : Nat) (A : Mat q) := ∀ i j, bits (A i j).natAbs + 1 ≤ a

theorem matBits_spec (hf : Contract f price) (U s a b : Nat)
    (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) (A B : Mat q)
    (hA : Bounded a A) (hB : Bounded b B) :
    let z := matBits f q U s a b (store a A) (store b B)
    z.1 = store s (mul A B) ∧ z.2 ≤ q^3 * (price s + (11+U)*s) := by
  have h (i j : Fin q) :
      let z := dotBits f U s a b (get (store a A) i) (fun k => get (store b B) k j) (List.finRange q)
      z.1 = encode s (mul A B i j) ∧ z.2 ≤ q * (price s + (11+U)*s) := by
    have he : get (store a A) i = fun k => encode a (A i k) := funext (get_store a A i)
    simp only [he, get_store]
    obtain ⟨h₁,h₂⟩ := dotBits_spec hf U s a b hs ha hb (A i) (fun k => B k j)
      (hA i) (fun k => hB k j) (List.finRange q)
    refine ⟨h₁,Nat.le_trans h₂ ?_⟩
    rw [List.length_finRange, show 11+U = (10+U)+1 by omega, Nat.succ_mul, ← Nat.add_assoc,
      Nat.mul_add q _ s]
    have := Nat.le_mul_of_pos_left s (Nat.zero_lt_of_lt i.isLt)
    omega
  simp only [matBits, readMatrix_eq]
  constructor
  · simp only [tabulate_first,store]
    apply congrArg Array.ofFn
    funext j
    apply congrArg Array.ofFn
    exact funext fun i => (h i j).1
  · rw [show q^3 = q*(q*q) by rw [Nat.pow_succ,Nat.pow_two,Nat.mul_assoc],
      Nat.mul_assoc,Nat.mul_assoc]
    exact tabulate_le _ _ fun j => tabulate_le _ _ fun i => (h i j).2

end HookLean.BinaryWord
