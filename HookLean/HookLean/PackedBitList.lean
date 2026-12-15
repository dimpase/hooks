import HookLean.PackedBitBatch
import HookLean.PackedBitPoint

/-!
# The simultaneous hook algorithm using binary count words

The result is a list of signed words in leg order. Each bound includes
all preparation, signs, accumulation and emission charges. Exact decoding
follows from the uniform bound on all partial hook lists.
-/

namespace HookLean.BitModel

open BinaryWord TreeWork Index
open Packed hiding encode decode

/-- The padded size tape is the encoding of the binary size parameter.
`Index.listWords` accepts this tape explicitly. -/
def binaryHooks (k : Nat) (a b : Bits.Axis) (n : Nat) : List Word × Nat :=
  listWords k n (Bits.encode (bits n) n) a b

theorem binaryHooks_input (k : Nat) (hk : 0 < k) (a b : Bits.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    Refines (List.map (encode (OutputBound.width k n))) (binaryHooks k a b n)
      (hooksBinary k a b n) :=
  listWords_refines k n _ hk a b hd he

theorem binaryHooks_refines (k : Nat) (hk : 0 < k) (a b : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    Refines (List.map (encode (OutputBound.width k n)))
      (binaryHooks k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b) n)
      (hooks k a b n) := by
  have h := binaryHooks_input k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
    (by simpa using hd) (by simpa using he) n
  have hr := hooksBinary_refines k a b n
  exact ⟨h.1.trans (congrArg (List.map (encode _)) hr.1),Nat.le_trans h.2 hr.2⟩

theorem binaryHooks_result (k : Nat) (hk : 0 < k) (a b : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) (hn : n ≠ 0)
    (ha : Paired.size a = n) (hb : Paired.size b = n) :
    (binaryHooks k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b) n).1.map decode =
      Dense.allHooks k a b n := by
  rw [(binaryHooks_refines k hk a b hd he n).1, hooks_result, List.map_map]
  have h := OutputBound.batch_width hk a b hd he n hn ha hb (List.Sublist.refl _)
  exact (List.map_congr_left (g := id) (fun x hx => decode_encode (h x hx))).trans
    (List.map_id _)

theorem binaryHooks_le (k : Nat) (hk : 0 < k) (a b : Paired.Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) (hn : n ≠ 0) :
    (binaryHooks k (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b) n).2 ≤
      listFactor k * n * bits n :=
  Nat.le_trans (binaryHooks_refines k hk a b hd he n).2
    (hooks_le k hk a b hd he n hn)

end HookLean.BitModel
