import HookLean.SystemStore
import HookLean.PackedBitDense

/-!
# Binary signs, emissions and summation across permutation triples

Each signed word has a fixed width. Applying a negative sign subtracts
the word from zero using the binary subtractor. Only the low bits of
leg lengths and inversion counts enter the signs. Accumulation uses
the fixed-width full adder. The representation lemmas work modulo the
word size, with exact decoding supplied by the output bounds.
-/

namespace HookLean.BitModel.Index

open Dense BinaryWord
open Packed hiding encode decode

variable {W s m I U : Nat}

/-- The phase price pays for visits to tape references, low-bit reads
and XOR gates. The remaining allowance covers signed count operations. -/
theorem output_allowance (hu : units W s m I ≤ U) : 32*(m+1) + 16*s ≤ U := by
  have h := Nat.le_mul_of_pos_right (m+1) (Nat.pow_pos (n := 2) (Nat.succ_pos W))
  change m+1 ≤ (m+1)*(W+1)^2 at h
  have hu := piece_le hu
  unfold piece at hu
  omega

/-- Copy an intermediate or final result onto an output tape. -/
def emitWord (x : Word) : Word × Nat := (x.map id, 2*x.length+1)

theorem emitWord_encode (s : Nat) (x : Int) :
    emitWord (encode s x) = (encode s x,2*s+1) := by
  simp [emitWord]

/-- Conditional negation with a two's-complement subtractor. -/
def signWord (s : Nat) (neg : Bool) (x : Word) : Word × Nat :=
  if neg then
    let v := sub (List.replicate s false) x
    (v.1, v.2+s+2)
  else (x,2)

theorem signWord_encode (s e : Nat) (x : Int) :
    (signWord s (e.testBit 0) (encode s x)).1 = encode s (withSign e x) ∧
    (signWord s (e.testBit 0) (encode s x)).2 ≤ 13*s+2 := by
  rcases (show e%2 = 0 ∨ e%2 = 1 by omega) with h|h <;>
    simp [signWord, Nat.testBit_zero, h, withSign, ← encode_zero, sub_encode] <;> omega

theorem xor_low (x y : Nat) : (x.testBit 0 ^^ y.testBit 0) = (x+y).testBit 0 := by
  rcases (show x%2 = 0 ∨ x%2 = 1 by omega) with hx|hx <;>
    rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with hy|hy <;>
    simp [Nat.testBit_zero, Nat.add_mod x y 2, hx, hy]

/-- Each visit allows the list concatenation, reference access, head
bit read, XOR and traversal overhead. -/
def phaseWord : Bits.Axis → Bool × Nat
  | [] => (false,1)
  | x :: xs =>
    let r := phaseWord xs
    (x.2.headD false ^^ r.1,r.2+8)

theorem phaseWord_eq (a : Bits.Axis) :
    phaseWord a = ((Bits.phase a).testBit 0,8*a.length+1) := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [phaseWord, ih, List.length_cons]
    change (x.2.headD false ^^ (Bits.phase xs).testBit 0, 8*xs.length+1+8) =
      (((x.2.headD false).toNat + Bits.phase xs).testBit 0,8*(xs.length+1)+1)
    rw [← xor_low]
    have h (b : Bool) : b.toNat.testBit 0 = b := by cases b <;> rfl
    rw [h]
    congr 1

/-- Apply the two signs and emit one term. Five extra operations cover
three reads of inversion parity and two XOR gates. -/
def signedOutput (s : Nat) (t : Bits.Triple) (v : Word × Nat) : Word × Nat :=
  let p := phaseWord (t.1.2 ++ t.2.1.2 ++ t.2.2.2)
  let a := signWord s p.1 v.1
  let d := (t.1.1.testBit 0 ^^ t.2.1.1.testBit 0) ^^ t.2.2.1.testBit 0
  let b := signWord s d a.1
  let r := emitWord b.1
  (r.1,v.2 + p.2 + a.2 + 5 + b.2 + r.2)

theorem signedOutput_refines (hu : units W s m I ≤ U) (t : Bits.Triple)
    (ht : t.1.2.length+t.2.1.2.length+t.2.2.2.length ≤ m)
    {v : Word × Nat} {y : Int × Nat} (h : Refines (encode s) v y) :
    (signedOutput s t v).1 = encode s (withSign (t.1.1+t.2.1.1+t.2.2.1)
      (withSign (Bits.phase (t.1.2++t.2.1.2++t.2.2.2)) y.1)) ∧
    (signedOutput s t v).2 + 10*s ≤ y.2 + 5*U := by
  have h₀ := output_allowance hu
  have h₁ := signWord_encode s (Bits.phase (t.1.2++t.2.1.2++t.2.2.2)) y.1
  have h₂ := signWord_encode s (t.1.1+t.2.1.1+t.2.2.1)
    (withSign (Bits.phase (t.1.2++t.2.1.2++t.2.2.2)) y.1)
  obtain ⟨hx,hc⟩ := h
  simp only [signedOutput, phaseWord_eq, List.length_append, hx, h₁.1, xor_low, h₂.1,
    emitWord_encode, true_and]
  omega

/-- Add the encoded words from the right, starting from a fixed zero
word. The circuit writes the final sum on its last addition. -/
def sumWords (s : Nat) : List Word → Word × Nat
  | [] => (List.replicate s false,0)
  | x::xs =>
    let prev := sumWords s xs
    let v := add x prev.1
    (v.1, v.2+prev.2)

theorem sumWords_encode (s : Nat) (xs : List Int) :
    sumWords s (xs.map (encode s)) = (encode s xs.sum,xs.length*(10*s)) := by
  induction xs with
  | nil => simp [sumWords, encode_zero]
  | cons x xs ih =>
    simp only [List.map_cons, sumWords, ih, add_encode, List.sum_cons,
      List.length_cons]
    rw [Nat.succ_mul xs.length, Nat.add_comm (10*s)]

/-- The first charge of each term pays for the table evaluation and
signs. The second is the setup charge for its paired equations. -/
def aggregate (s w : Nat) (f : Bits.Triple → (Word × Nat) × Nat)
    (a b c : Bits.Axis) : Word × Nat :=
  let ts := Bits.triples a b c
  let vs := ts.1.map f
  let z := sumWords s (vs.map fun x => x.1.1)
  (z.1, ts.2*w + (vs.map Prod.snd).sum + ((vs.map fun x => x.1.2).sum + z.2))

private theorem term_charges (s : Nat) (f : Bits.Triple → (Word × Nat) × Nat)
    (g : Bits.Triple → (Int × Nat) × Nat) (xs : List Bits.Triple)
    (h : ∀ t ∈ xs, (f t).1.2 + 10*s ≤ (g t).1.2 ∧ (f t).2 ≤ (g t).2) :
    ((xs.map f).map Prod.snd).sum ≤ ((xs.map g).map Prod.snd).sum ∧
    ((xs.map f).map fun x => x.1.2).sum + xs.length*(10*s) ≤
      ((xs.map g).map fun x => x.1.2).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    specialize ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    obtain ⟨ha,hb⟩ := h x List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Nat.succ_mul xs.length]
    omega

/-- The addition allowance per term is consumed by the accumulator.
The statement applies to both the direct method and the product tree. -/
theorem aggregate_refines (s w : Nat) (f : Bits.Triple → (Word × Nat) × Nat)
    (g : Bits.Triple → (Int × Nat) × Nat) (a b c : Bits.Axis)
    (h : ∀ t ∈ (Bits.triples a b c).1, (f t).1.1 = encode s (g t).1.1 ∧
      (f t).1.2 + 10*s ≤ (g t).1.2 ∧ (f t).2 ≤ (g t).2) :
    let ts := Bits.triples a b c
    let vs := ts.1.map g
    Refines (encode s) (aggregate s w f a b c)
      ((vs.map (fun x => x.1.1)).sum,
        ts.2*w + (vs.map Prod.snd).sum + (vs.map (fun x => x.1.2)).sum) := by
  let xs := (Bits.triples a b c).1
  have he : ((xs.map f).map fun x => x.1.1) =
      ((xs.map g).map fun x => x.1.1).map (encode s) := by
    simp only [List.map_map]
    exact List.map_congr_left fun t ht => (h t ht).1
  obtain ⟨ha,hb⟩ := term_charges s f g xs fun t ht => (h t ht).2
  dsimp only [aggregate]
  rw [he, sumWords_encode, List.length_map, List.length_map]
  exact ⟨rfl, Nat.add_le_add (Nat.add_le_add_left ha _) hb⟩

private theorem insertion_length (x : Bits.Tape) (i : Nat) (xs : List Bits.Tape)
    {u : Bits.Ordering} (hu : u ∈ (Bits.insert x i xs).1) : u.2.length = xs.length + 1 := by
  induction xs generalizing i u with
  | nil =>
    simp only [Bits.insert, List.mem_singleton] at hu
    subst u
    rfl
  | cons y ys ih =>
    simp only [Bits.insert, List.mem_cons, List.mem_map] at hu
    rcases hu with rfl | ⟨v,hv,rfl⟩
    · rfl
    · exact congrArg Nat.succ (ih _ hv)

private theorem ordering_length (xs : List Bits.Tape) {u : Bits.Ordering}
    (hu : u ∈ (Bits.arrange xs).1) : u.2.length = xs.length := by
  induction xs generalizing u with
  | nil =>
    simp only [Bits.arrange, List.mem_singleton] at hu
    subst u
    rfl
  | cons x xs ih =>
    simp only [Bits.arrange, meterMap_result, List.mem_flatten, List.mem_map] at hu
    obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := hu
    rw [insertion_length _ _ _ hu, ih hv]
    rfl

theorem plan_length {a : Bits.Axis} {u : Bits.Plan} (hu : u ∈ (Bits.enumerate a).1) :
    u.2.length = a.length := by
  simp only [Bits.enumerate, List.mem_map] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  simp only [List.length_zip, ordering_length _ hv, List.length_map, Nat.min_self]

theorem triple_lengths {a b c : Bits.Axis} {t : Bits.Triple}
    (ht : t ∈ (Bits.triples a b c).1) :
    t.1.2.length = a.length ∧ t.2.1.2.length = b.length ∧ t.2.2.2.length = c.length := by
  simp only [Bits.triples, PlanWork.cross] at ht
  obtain ⟨hx,hyz⟩ := mem_pairs ht
  obtain ⟨hy,hz⟩ := mem_pairs hyz
  exact ⟨plan_length hx,plan_length hy,plan_length hz⟩

theorem pair_lengths {a b : Bits.Axis} {t : Bits.Pair} (ht : t ∈ (Bits.doubles a b).1) :
    t.1.2.length = a.length ∧ t.2.2.length = b.length := by
  simp only [Bits.doubles, PlanWork.cross] at ht
  obtain ⟨hx,hy⟩ := mem_pairs ht
  exact ⟨plan_length hx,plan_length hy⟩

end HookLean.BitModel.Index
