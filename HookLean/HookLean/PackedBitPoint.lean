import HookLean.PackedBitWords
import HookLean.SystemRun

/-!
# The direct algorithm using binary count words

All inputs, stored tables, intermediate results and the final sum use
bits. The width is uniform over all plans. The result theorem decodes
the final word using the bound for the full signed sum.
-/

namespace HookLean.BitModel

open BinaryWord TreeWork
open Packed hiding encode decode

namespace Index

def pointTerm (k n : Nat) (t : Bits.Triple) : (Word × Nat) × Nat :=
  let a := t.1.2
  let b := t.2.1.2
  let c := t.2.2.2
  let columns := PlanWork.compileColumns a.length b.length c.length
  let targets := Bits.prepare a b c
  let v := scanValue (addressBits k) (OutputBound.width k n) (bits n) (8*k^2)
    columns.1 targets.1 (bits n)
  (signedOutput (OutputBound.width k n) t v,
    Bits.setupCharge (a.length+b.length+c.length) (word k n) columns.2 targets.2)

theorem pointTerm_refines (k n : Nat) (hk : 0 < k) (t : Bits.Triple)
    (ht : t.1.2.length+t.2.1.2.length+t.2.2.2.length ≤ 3*k) :
    let x := pointTerm k n t
    let y := Bits.singleTerm (uniform (word k n)) k n (word k n) t
    x.1.1 = encode (OutputBound.width k n) y.1.1 ∧
    x.1.2 + 10 * OutputBound.width k n ≤ y.1.2 ∧ x.2 ≤ y.2 := by
  have hm : 2*(t.1.2.length+t.2.1.2.length+t.2.2.2.length) ≤ 6*k := by omega
  have hu := units_word k n hm
  have h := scanValue_refines (temp_space hk hm) hu
    (PlanWork.compileColumns t.1.2.length t.2.1.2.length t.2.2.2.length).1
    (Bits.prepare t.1.2 t.2.1.2 t.2.2.2).1 (bits n)
  obtain ⟨hv,hc⟩ := signedOutput_refines hu t (by omega) h
  refine ⟨hv,Nat.le_trans hc ?_,Nat.le_refl _⟩
  dsimp only [Bits.singleTerm, Dense.Prices.termExtra, uniform]
  omega

end Index

open Index

/-- The stored direct algorithm, returning one signed word and a bit
charge on the indexed model. -/
def binarySingle (k : Nat) (a b c : Bits.Axis) (n : Nat) : Word × Nat :=
  aggregate (OutputBound.width k n) (word k n) (pointTerm k n) a b c

theorem binarySingle_input (k : Nat) (hk : 0 < k) (a b c : Bits.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    Refines (encode (OutputBound.width k n)) (binarySingle k a b c n)
      (singleBinary k a b c n) := by
  apply aggregate_refines _ _ (pointTerm k n)
    (Bits.singleTerm (uniform (word k n)) k n (word k n)) a b c
  intro t ht
  obtain ⟨hx,hy,hz⟩ := triple_lengths ht
  exact pointTerm_refines k n hk t (by omega)

theorem binarySingle_refines (k : Nat) (hk : 0 < k) (a b c : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    Refines (encode (OutputBound.width k n))
      (binarySingle k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
        (Bits.encodeAxis (bits n) c) n) (single k a b c n) := by
  have h := binarySingle_input k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
    (Bits.encodeAxis (bits n) c) (by simpa using hd) (by simpa using he) (by simpa using hf) n
  have hr := singleBinary_refines k a b c n
  exact ⟨h.1.trans (congrArg (encode _) hr.1),Nat.le_trans h.2 hr.2⟩

theorem binarySingle_result (k : Nat) (hk : 0 < k) (a b c : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    decode (binarySingle k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).1 = Dense.signedFormula k a b c n := by
  rw [(binarySingle_refines k hk a b c hd he hf n).1, single_result]
  exact decode_encode (OutputBound.signedFormula_width hk a b c hd he hf n)

theorem binarySingle_le (k : Nat) (hk : 0 < k) (a b c : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (binarySingle k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n).2 ≤ singleFactor k * (bits n)^2 :=
  Nat.le_trans (binarySingle_refines k hk a b c hd he hf n).2
    (single_le k hk a b c hd he hf n)

end HookLean.BitModel
