import HookLean.PackedMul
import HookLean.PackedBitCore

/-!
# Balanced products of binary matrices

Every child result is stored at the width required for its own block.
A parent reads and sign-extends these words before the multiplication.
At a split of t inputs, besides the per-entry work we reserve
q³ U (N+2)t for traversal, the two input interfaces and the output
interface. U includes the address width of the original list. In
particular the length, drop and take traversals are not constant-time.
For singleton input the outer wrapper returns the input itself.
-/

namespace HookLean.BinaryWord
open TreeWork Products

variable {q m : Nat} {f : Multiplier} {price : Nat → Nat}

def unpack (q : Nat) (T : Matrix) : Packed.Matrix :=
  Packed.encode (fun i j : Fin q => decode (get T i j))

theorem unpack_store {s : Nat} {A : Mat q} (h : Bounded s A) :
    unpack q (store s A) = Packed.encode A := by
  unfold unpack
  apply congrArg Packed.encode
  funext i j
  rw [get_store,decode_encode (h i j)]

/-- The upper price for comparing the metered circuit to the
integer product. This is not itself the charge of the circuit. -/
def tariff (price : Nat → Nat) (U s : Nat) :=
  (price s + (11+U)*s) + U*s

def combine (f : Multiplier) (q U s a b : Nat) (X Y : Matrix × Nat) : Matrix × Nat :=
  let z := matBits f q U s a b X.1 Y.1
  (z.1, X.2 + Y.2 + (z.2 + q^3 * (U*s)))

private theorem combine_spec (hf : Contract f price) (U s a b : Nat)
    (hs : 0 < s) (ha : a ≤ s) (hb : b ≤ s) {A B : Mat q}
    (hA : Bounded a A) (hB : Bounded b B)
    {X Y : Matrix × Nat} {u v : Nat}
    (hx : X.1 = store a A ∧ X.2 ≤ u) (hy : Y.1 = store b B ∧ Y.2 ≤ v) :
    let z := combine f q U s a b X Y
    z.1 = store s (mul A B) ∧ z.2 ≤ u + v + q^3 * tariff price U s := by
  obtain ⟨he,hc⟩ := matBits_spec hf U s a b hs ha hb A B hA hB
  simp only [combine,hx.1,hy.1,he,tariff,true_and]
  rw [Nat.mul_add (q^3) _ (U*s)]
  exact Nat.add_le_add (Nat.add_le_add hx.2 hy.2) (Nat.add_le_add_right hc _)

/-- The stored computation, including explicit loops over the summands
inside each combine step. A leaf receives the signed representation of
an entry from the digit scan. Its parent pays for the interface. -/
def chain (f : Multiplier) (q U N : Nat) (ms : List Matrix) : Matrix × Nat :=
  if _h : ms.length ≤ 1 then
    match ms with
    | [] => (#[],0)
    | M::_ => (M,0)
  else
    let t := ms.length
    let k := t/2
    let hi := chain f q U N (ms.drop k)
    let lo := chain f q U N (ms.take k)
    combine f q U (precision N t) (precision N (t-k)) (precision N (min k t)) hi lo
termination_by ms.length
decreasing_by all_goals simp; omega

private theorem block_width (c : Fin q → Carry.Vec m) (hc : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (ts : List Nat)
    (ht : 0 < ts.length) : Bounded (precision A.length ts.length) (block c A b ts) :=
  input_width c hc A b ts ht (Nat.le_refl _)

theorem chain_spec (hf : Contract f price) (U : Nat)
    (c : Fin q → Carry.Vec m) (hc : Function.Injective c)
    (A : List (Carry.Column m)) (b : Carry.Vec m) (ts : List Nat) (ht : 0 < ts.length) :
    let ds := ts.map (digitMatrix c A b)
    let y := chain f q U A.length (ds.map (store (A.length+2)))
    y.1 = store (precision A.length ts.length) (block c A b ts) ∧
      y.2 ≤ (compute (tariff price U) A.length ds).2 := by
  by_cases hs : ts.length ≤ 1
  · match ts with
    | [] => simp at ht
    | [t] =>
      have he := compute_result (tariff price U) A.length [digitMatrix c A b t]
      rw [compute, dite_eq_left (by simp)] at he
      simp only [List.map_cons,List.map_nil,block,← he,List.length_cons,List.length_nil]
      rw [chain, dite_eq_left (by simp)]
      simp only [precision,Nat.zero_add,Nat.mul_one]
      exact ⟨rfl,Nat.zero_le _⟩
    | _::_::_ => simp at hs
  · let k := ts.length/2
    have hd : 0 < (ts.drop k).length := by rw [List.length_drop]; unfold k; omega
    have hl : 0 < (ts.take k).length := by rw [List.length_take]; unfold k; omega
    have hh := chain_spec hf U c hc A b (ts.drop k) hd
    have ht' := chain_spec hf U c hc A b (ts.take k) hl
    have hm := combine_spec hf U (precision A.length ts.length)
      (precision A.length (ts.drop k).length) (precision A.length (ts.take k).length)
      (Nat.mul_pos (by omega) ht)
      (Nat.mul_le_mul_left _ (by rw [List.length_drop]; omega))
      (Nat.mul_le_mul_left _ (by rw [List.length_take]; omega))
      (block_width c hc A b _ hd) (block_width c hc A b _ hl) hh ht'
    dsimp only
    rw [chain,dite_eq_right (by simpa only [List.length_map] using hs),
      compute,dite_eq_right (by simpa only [List.length_map] using hs),
      block,balanced,dite_eq_right (by simpa only [List.length_map] using hs)]
    simp only [k,block,List.length_map,List.length_drop,List.length_take,← List.map_drop,
      ← List.map_take] at hm ⊢
    exact hm
termination_by ts.length
decreasing_by all_goals simp; omega

/-- No materialization work is required when a product consists of
one matrix. With two or more matrices the top node pays for unpacking. -/
def product (f : Multiplier) (U : Nat) : Packed.Routine := fun q N ms =>
  if ms.length ≤ 1 then
    (ms.headD (Packed.encode (fun i : Fin q => basis i)),0)
  else
    let p := chain f q U N (ms.map (store (N+2) ∘ Packed.decode q))
    (unpack q p.1,p.2)

theorem compute_mono {p p' : Nat → Nat} (h : ∀ u, p u ≤ p' u)
    (N : Nat) (ms : List (Mat q)) :
    (compute p N ms).2 ≤ (compute p' N ms).2 := by
  fun_induction compute p N ms with
  | case1 _ _ => exact Nat.zero_le _
  | case2 ms hs k hi lo ih₁ ih₂ =>
    conv => rhs; rw [compute, dite_eq_right hs]
    exact Nat.add_le_add (Nat.add_le_add ih₁ ih₂) (Nat.mul_le_mul_left _ (h _))

theorem product_refines (hf : Contract f price) (U L : Nat) {p : Nat → Nat}
    (hp : ∀ s, tariff price U s ≤ p s) :
    Packed.ProductRefines (product f U) p L := by
  intro q m c hc A b
  dsimp only
  rw [Packed.tree_encode]
  by_cases hl : L ≤ 1
  · have he : (matrices c A b L).length ≤ 1 := by simp [matrices,hl]
    rw [product,ite_eq_left (by simpa only [List.length_map] using he),compute,dite_eq_left he]
    cases matrices c A b L <;> exact ⟨rfl,Nat.le_refl _⟩
  · have ht : 0 < (List.range L).length := by rw [List.length_range]; omega
    obtain ⟨he,hu⟩ := chain_spec hf U c hc A b _ ht
    have hw := block_width c hc A b _ ht
    have hd : (matrices c A b L).length = L := by simp [matrices]
    rw [product,ite_eq_right (by simpa only [List.length_map,hd] using hl)]
    have hc' : ((matrices c A b L).map Packed.encode).map
          (store (A.length+2) ∘ Packed.decode q) =
          (matrices c A b L).map (store (A.length+2)) := by
      simp only [List.map_map,Function.comp_def,Packed.decode_encode]
    simp only [hc']
    simp only [Prod.map,id_eq,compute_result,matrices,he,unpack_store hw]
    exact ⟨rfl,Nat.le_trans hu (compute_mono hp _ _)⟩

end HookLean.BinaryWord
