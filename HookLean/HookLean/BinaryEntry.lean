import HookLean.BinaryCost
import HookLean.SystemSlot

/-!
# Reading the root entry of a product of digit matrices

The input is already a sequence of binary matrices. The output is
the single word at incoming and outgoing carry zero, sign-extended
to the common precision of all permutation terms.
-/

namespace HookLean.BitModel.Index
open BinaryWord TreeWork Products

variable {m q k n : Nat} {f : Multiplier} {price : Nat → Nat}

/-- Allow one read through each array index and the final sign extension. -/
def rootCost (W s : Nat) := 2*transfer W s + 3*s

theorem rootCost_le (k n : Nat) :
    rootCost (addressBits k) (OutputBound.width k n) ≤ word k n := by
  have h := units_word k n (Nat.zero_le _)
  unfold rootCost transfer units at *
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h
  omega

def rootAt (f : Multiplier) (k L N : Nat) (z : Fin q)
    (ms : List BinaryWord.Matrix) : Word × Nat :=
  let p := chain f q (base k * bits L) N ms
  let s := precision (OutputBound.rate k) L
  (extend (s - precision N L) (get p.1 z z),p.2 + rootCost (addressBits k) s)

def rootEntry (f : Multiplier) (k n N : Nat) (z : Fin q)
    (ms : List BinaryWord.Matrix) : Word × Nat :=
  rootAt f k (bits n) N z ms

def rootPrice (price : Nat → Nat) (k n : Nat) :=
  internal (tariff price (leafWord k n)) k

/-- Compare a binary product with the integer reference computation,
including the final cost of reading the answer. -/
theorem root_refines (h : Contract f price) (k n : Nat) (c : Fin q → Carry.Vec m)
    (hc : Function.Injective c) (A : List (Carry.Column m)) (b : Carry.Vec m) (z : Fin q)
    (hN : A.length ≤ OutputBound.rate k) :
    let ds := matrices c A b (bits n)
    let ps := Packed.tree q (rootPrice price k n) A.length (ds.map Packed.encode)
    Refines (encode (OutputBound.width k n))
      (rootEntry f k n A.length z (ds.map (store (A.length+2))))
      (Packed.decode q ps.1 z z,ps.2 + word k n) := by
  have ht : 0 < (List.range (bits n)).length := by rw [List.length_range]; exact Nat.succ_pos _
  obtain ⟨he,hu⟩ := chain_spec h (leafWord k n) c hc A b _ ht
  have hw := input_width c hc A b _ ht (Nat.le_refl _) z z
  rw [List.length_range] at he hw
  have hp : precision A.length (bits n) ≤ OutputBound.width k n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hN 2)
  dsimp only [Refines,rootEntry,rootAt]
  rw [← leafWord, ← OutputBound.width]
  rw [Packed.tree_encode]
  simp only [Prod.map,id_eq,compute_result,Packed.decode_encode,matrices,he,get_store,
    extend_encode hw,Nat.add_sub_of_le hp]
  refine ⟨rfl,Nat.add_le_add (Nat.le_trans hu ?_) (rootCost_le ..)⟩
  exact compute_mono (fun _ => Nat.le_add_right _ _) _ _

end HookLean.BitModel.Index
