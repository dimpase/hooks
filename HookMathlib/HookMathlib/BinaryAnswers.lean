import HookLean.BinaryInterface
import HookMathlib.Algorithm
import HookMathlib.Lengthen

/-!
# From Frobenius tapes to the ordinary binary digits of a multiplicity

The three input predicates specify binary coordinates, with either zero
convention. There are no padded-width, size or rank parameters in the
programs. For the product calculation, correctness already holds with
the verified quadratic multiplier.
-/

noncomputable section
namespace HookLean.Young
open BitModel TreeWork

variable {n k : ℕ} {x y z : Packed.Bits.Axis}
variable {μ ν ξ : Nat.Partition n}

theorem three_coordinates (hx : Input.Represents x (axis μ)) (hy : Input.Represents y (axis ν))
    (hz : Input.Represents z (axis ξ)) :
    Binary.Valid x y z (axis μ) (axis ν) (axis ξ) n :=
  ⟨hx,hy,hz,size_axis μ,(size_axis ν).le,(size_axis ξ).le⟩

theorem two_coordinates (hx : Input.Represents x (axis μ)) (hy : Input.Represents y (axis ν)) :
    Binary.Valid x y [] (axis μ) (axis ν) [] n :=
  ⟨hx,hy,.nil,size_axis μ,(size_axis ν).le,Nat.zero_le _⟩

theorem direct_word (hn : 0 < n) (hk : 0 < k) (hμ : (axis μ).length ≤ k)
    (hν : (axis ν).length ≤ k) (hξ : (axis ξ).length ≤ k) :
    (Binary.direct k hk (Binary.ready n (axis μ) (axis ν) (axis ξ))).1 =
      BinaryWord.encode (OutputBound.width k n) (kronecker μ ν ξ : ℤ) := by
  rw [Binary.direct_eq, (binarySingle_refines k hk _ _ _ hμ hν hξ n).1]
  rw [length_axis] at hμ hν hξ
  rw [(single_answers μ ν ξ hn hk hμ hν hξ (fun _ => 0)).1]

theorem product_word {f : BinaryWord.Multiplier} {price : ℕ → ℕ}
    (hf : BinaryWord.Contract f price) (hn : 0 < n) (hk : 0 < k)
    (hμ : (axis μ).length ≤ k) (hν : (axis ν).length ≤ k) (hξ : (axis ξ).length ≤ k) :
    (Binary.product f k hk (Binary.ready n (axis μ) (axis ν) (axis ξ))).1 =
      BinaryWord.encode (OutputBound.width k n) (kronecker μ ν ξ : ℤ) := by
  rw [Binary.product_eq, binaryFast_result hf k hk _ _ _ hμ hν hξ n]
  rw [length_axis] at hμ hν hξ
  rw [matrix_correct μ ν ξ hn.ne' hk hμ hν hξ]

def hookAnswers (μ ν : Nat.Partition n) : List ℕ :=
  List.ofFn fun t : Fin n => kronecker μ ν (hookPartition n t t.isLt)

theorem batch_words (hn : 0 < n) (hk : 0 < k) (hμ : (axis μ).length ≤ k)
    (hν : (axis ν).length ≤ k) :
    (Binary.batch k hk (Binary.ready n (axis μ) (axis ν) [])).1 =
      (hookAnswers μ ν).map (fun x : ℕ => BinaryWord.encode (OutputBound.width k n) (x : ℤ)) := by
  rw [Binary.batch_eq, (binaryHooks_refines k hk _ _ hμ hν n).1]
  rw [length_axis] at hμ hν
  rw [list_answer μ ν hn hk hμ hν]
  simp [hookAnswers, List.map_ofFn, Function.comp_def]

theorem width_value (hn : 0 < n) (hk : 0 < k) (hμ : (axis μ).length ≤ k)
    (hν : (axis ν).length ≤ k) (hξ : (axis ξ).length ≤ k) :
    bits (kronecker μ ν ξ) ≤ OutputBound.width k n := by
  rw [length_axis] at hμ hν hξ
  exact Nat.le_of_lt (kronecker_bits μ ν ξ hn.ne' hk hμ hν hξ)

theorem width_list (hn : 0 < n) (hk : 0 < k) (hμ : (axis μ).length ≤ k)
    (hν : (axis ν).length ≤ k) :
    ∀ v ∈ hookAnswers μ ν, bits v ≤ OutputBound.width k n := by
  intro v hv
  obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hv
  apply width_value hn hk hμ hν
  rw [length_axis]
  change rank (hookPartition n t t.isLt) ≤ k
  rw [rank_hook]
  exact hk

theorem binary_single (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    (Binary.single x y z).1 = Binary.digits (kronecker μ ν ξ) := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hf⟩ := h.dm
  have hk := Binary.positive x y z
  rw [Binary.single, Binary.run_value _ _ h, direct_word hn hk hd he hf]
  exact (Output.format_correct _ _ (width_value hn hk hd he hf)).1

theorem binary_fast {f : BinaryWord.Multiplier} {price : ℕ → ℕ}
    (hf : BinaryWord.Contract f price) (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    (Binary.fast f x y z).1 = Binary.digits (kronecker μ ν ξ) := by
  have h := three_coordinates hx hy hz
  obtain ⟨hd,he,hg⟩ := h.dm
  have hk := Binary.positive x y z
  rw [Binary.fast, Binary.run_value _ _ h, product_word hf hn hk hd he hg]
  exact (Output.format_correct _ _ (width_value hn hk hd he hg)).1

theorem binary_schoolbook (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) (hz : Input.Represents z (axis ξ)) :
    (Binary.fast BinaryWord.schoolbook x y z).1 = Binary.digits (kronecker μ ν ξ) :=
  binary_fast BinaryWord.schoolbook_contract hn hx hy hz

theorem binary_hooks (hn : 0 < n) (hx : Input.Represents x (axis μ))
    (hy : Input.Represents y (axis ν)) :
    (Binary.hooks x y).1 = (hookAnswers μ ν).map Binary.digits := by
  have h := two_coordinates hx hy
  obtain ⟨hd,he,_⟩ := h.dm
  have hk := Binary.positive x y []
  rw [Binary.hooks, Binary.run_value _ _ h, batch_words hn hk hd he]
  exact (Output.formatList_correct _ _ (width_list hn hk hd he)).1

end HookLean.Young
