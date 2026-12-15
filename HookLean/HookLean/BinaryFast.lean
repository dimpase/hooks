import HookLean.BinaryAccess
import HookLean.SystemLeaf
import HookLean.PackedBitWords

/-!
# Signed binary computation by balanced matrix products

Leaf tables, intermediate matrices and the final sum are binary words.
The only scalar arithmetic parameter is a multiplier with a local contract.
The comparison with the integer algorithm includes both the matrix data
and the charges for preparing, accessing and combining them.
-/

namespace HookLean.BitModel
open TreeWork BinaryWord PlanWork
open Packed hiding encode decode

variable {f : Multiplier} {price : Nat → Nat} {k n m : Nat}

namespace Index

/-- Binary carry matrices and the entry from zero carry to zero carry,
before applying the two signs for a permutation triple. -/
def unsignedAt (f : Multiplier) (k : Nat) (hk : 0 < k) (L : Nat)
    (A : List (BinaryColumn m)) (T : Bits.Buffer) : Word × Nat :=
  let D := 8*k^2
  let z : Fin (D^m) := ⟨0,Nat.pow_pos (StateBound.width_pos hk)⟩
  let ms := leaves (addressBits k) (A.length+2) (bits L) D A T L
  let r := rootAt f k L A.length z ms.1
  (r.1, ms.2 + r.2)

def unsigned (f : Multiplier) (k : Nat) (hk : 0 < k) (n : Nat)
    (A : List (BinaryColumn m)) (T : Bits.Buffer) : Word × Nat :=
  unsignedAt f k hk (bits n) A T

theorem unsigned_refines (hf : Contract f price) (k : Nat) (hk : 0 < k) (n : Nat)
    (A : List (BinaryColumn m)) (b : Carry.Vec m)
    (hm : m ≤ 6*k) (hN : A.length ≤ 8*k^3+3*k) :
    let D := 8*k^2
    let z : Fin (D^m) := ⟨0,Nat.pow_pos (StateBound.width_pos hk)⟩
    let inputs := Packed.leaves (uniform (leafWord k n)) D (A.map BinaryColumn.decode) b (bits n)
    let ps := tree (D^m) (rootPrice price k n) A.length inputs.1
    Refines (encode (OutputBound.width k n)) (unsigned f k hk n A (Bits.pack b (bits n)))
      (Packed.decode (D^m) ps.1 z z, inputs.2 + ps.2 + word k n) := by
  let z : Fin ((8*k^2)^m) := ⟨0,Nat.pow_pos (StateBound.width_pos hk)⟩
  obtain ⟨he,hc⟩ := leaves_spec (temp_space hk hm)
    (units_leaf_length (n:=n) hm hN) A b (bits n)
  have h := root_refines hf k n (Products.box (8*k^2) m)
    (Products.box_injective _ _ (StateBound.width_pos hk)) (A.map BinaryColumn.decode) b z rfl
    (by rw [List.length_map]; unfold OutputBound.rate; omega)
  rw [List.length_map] at h
  dsimp only [unsigned,unsignedAt,Refines]
  rw [he, Packed.leaves_result _ _ _ _ (StateBound.width_pos hk), Nat.add_assoc]
  exact ⟨h.1, Nat.add_le_add hc h.2⟩

def rawTermAt (f : Multiplier) (k : Nat) (hk : 0 < k) (L : Nat)
    (t : Bits.Triple) : (Word × Nat) × Nat :=
  let a := t.1.2
  let b := t.2.1.2
  let c := t.2.2.2
  let columns := compileColumns a.length b.length c.length
  let targets := Bits.prepare a b c
  let v := unsignedAt f k hk L columns.1 targets.1
  (signedOutput (precision (OutputBound.rate k) L) t v,
    Bits.setupCharge (a.length+b.length+c.length) (base k * L) columns.2 targets.2)

def rawTerm (f : Multiplier) (k : Nat) (hk : 0 < k) (n : Nat)
    (t : Bits.Triple) : (Word × Nat) × Nat :=
  rawTermAt f k hk (bits n) t

theorem rawTerm_refines (h : Contract f price) (k : Nat) (hk : 0 < k) (n : Nat)
    (t : Bits.Triple)
    (hd : t.1.2.length ≤ k) (he : t.2.1.2.length ≤ k) (hf : t.2.2.2.length ≤ k)
    (ht : ∃ b : Carry.Vec (2*(t.1.2.length+t.2.1.2.length+t.2.2.2.length)),
      (Bits.prepare t.1.2 t.2.1.2 t.2.2.2).1 = Bits.pack b (bits n)) :
    let x := rawTerm f k hk n t
    let y := signedWith (uniform (leafWord k n)) (uniform (word k n))
      (fun q => tree q (rootPrice price k n)) k hk n (word k n) t
    x.1.1 = encode (OutputBound.width k n) y.1.1 ∧
    x.1.2 + 10 * OutputBound.width k n ≤ y.1.2 ∧ x.2 ≤ y.2 := by
  obtain ⟨b,hb⟩ := ht
  have hm : 2*(t.1.2.length+t.2.1.2.length+t.2.2.2.length) ≤ 6*k := by omega
  have hN := StateBound.column_count _ _ _ k hd he hf
  rw [← compileColumns_result, List.length_map] at hN
  have hu := unsigned_refines h k hk n _ b hm hN
  obtain ⟨hv,hc⟩ := signedOutput_refines (units_word k n hm) t (by omega) hu
  dsimp only [rawTerm, rawTermAt, signedWith, runStored, execute]
  rw [hb, List.length_map]
  refine ⟨hv, Nat.le_trans hc ?_, Nat.le_refl _⟩
  dsimp only [Packed.leaves, finishCost, uniform]
  omega

end Index

open Index

/-- Binary product-tree algorithm on padded Frobenius inputs. -/
def binaryFast (f : Multiplier) (k : Nat) (hk : 0 < k) (a b c : Bits.Axis) (n : Nat) :
    Word × Nat :=
  aggregate (OutputBound.width k n) (word k n) (rawTerm f k hk n) a b c

/-- Only the length of the size tape is needed by the product tree. -/
def binaryFastTape (f : Multiplier) (k : Nat) (hk : 0 < k) (a b c : Bits.Axis)
    (t : Bits.Tape) : Word × Nat :=
  aggregate (precision (OutputBound.rate k) t.length) (base k * t.length)
    (rawTermAt f k hk t.length) a b c

theorem binaryFastTape_eq (f : Multiplier) (k : Nat) (hk : 0 < k) (a b c : Bits.Axis)
    (n : Nat) :
    binaryFastTape f k hk a b c (Bits.encode (bits n) n) = binaryFast f k hk a b c n := by
  unfold binaryFastTape
  rw [Bits.encode_length]
  rfl

theorem binaryFast_refines (h : Contract f price) (k : Nat) (hk : 0 < k)
    (a b c : Paired.Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) :
    Refines (encode (OutputBound.width k n))
      (binaryFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
        (Bits.encodeAxis (bits n) c) n)
      (fast (tariff price (leafWord k n)) k hk a b c n) := by
  let g := signedWith (uniform (leafWord k n)) (uniform (word k n))
    (fun q => tree q (rootPrice price k n)) k hk n (word k n)
  suffices hr : Refines (encode (OutputBound.width k n))
      (binaryFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
        (Bits.encodeAxis (bits n) c) n)
      (solveBits (uniform (leafWord k n)) (uniform (word k n)) (rootPrice price k n)
        k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
        (Bits.encodeAxis (bits n) c) n (word k n)) by
    exact ⟨hr.1.trans (congrArg (encode _) (solveBits_result ..)),
      Nat.le_trans hr.2 (solveBits_le _ _ _ k hk a b c n _ (word_ge_stream k n))⟩
  apply aggregate_refines _ _ (rawTerm f k hk n) g
  intro t ht
  obtain ⟨hx,hy,hz⟩ := triple_lengths ht
  simp only [Bits.encodeAxis_length] at hx hy hz
  apply rawTerm_refines h k hk n t (by omega) (by omega) (by omega)
  simp only [Bits.triples_eq, Prod.map, List.mem_map] at ht
  obtain ⟨s,_,rfl⟩ := ht
  simp only [Bits.encodeTriple, Bits.encodePairPlan, Prod.map, Bits.encodePlan,
    Bits.prepare_eq]
  rw [Bits.encodeAxis_length, Bits.encodeAxis_length, Bits.encodeAxis_length]
  exact ⟨Paired.rhs s.1.2 s.2.1.2 s.2.2.2,rfl⟩

theorem binaryFast_result (h : Contract f price) (k : Nat) (hk : 0 < k)
    (a b c : Paired.Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) :
    (binaryFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).1 = encode (OutputBound.width k n)
      (Paired.sumPlans a b c (fun x y z => StateBound.matrixTerm k hk x y z n)) := by
  rw [(binaryFast_refines h k hk a b c hd he hf n).1, fast_result]

theorem binaryFast_le {C : Nat} (h : FastMultiplier f C) (k : Nat) (hk : 0 < k)
    (a b c : Paired.Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) :
    (binaryFast f k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).2 ≤ binaryFactor C k * treeLength n :=
  Nat.le_trans (binaryFast_refines h k hk a b c hd he hf n).2
    (fast_le_at _ _ k hk a b c hd he hf n (binary_tariff C k n))

end HookLean.BitModel
