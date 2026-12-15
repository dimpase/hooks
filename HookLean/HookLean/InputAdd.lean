import HookLean.InputWord

/-!
# Unsigned addition on unpadded tapes

Run the five-gate full adder until both tapes end, supplying zero
where one tape has ended. A live carry then produces one final bit.
The budget for a digit covers five gates, two end tests, two reads,
a write and up to six movements for advancing or resetting the tapes.
The terminal step reserves four units for two end tests and a possible
extra bit and movement.
-/

namespace HookLean.Input
open Packed.Bits TreeWork

private def finish : Tape → Bool → Tape × Nat
  | [], c => (if c then [true] else [], 4)
  | y::ys, c =>
    let z := fullAdder false y c
    let r := finish ys z.2
    (z.1::r.1, r.2+16)

/-- Unlike fixed-width addition this retains the final carry. -/
def plus : Tape → Tape → Bool → Tape × Nat
  | [], ys, c => finish ys c
  | x::xs, ys, c =>
    let z := fullAdder x (ys.headD false) c
    let r := plus xs ys.tail z.2
    (z.1::r.1, r.2+16)

private theorem plus_step (xs ys : Tape) (c : Bool) (h : ¬ (xs = [] ∧ ys = [])) :
    plus xs ys c =
      let z := fullAdder (xs.headD false) (ys.headD false) c
      let r := plus xs.tail ys.tail z.2
      (z.1::r.1, r.2+16) := by
  cases xs <;> cases ys <;> first | rfl | exact False.elim (h ⟨rfl,rfl⟩)

private theorem plus_value_step (xs ys : Tape) (c : Bool) :
    let z := fullAdder (xs.headD false) (ys.headD false) c
    decode xs + decode ys + c.toNat =
      z.1.toNat + 2*(decode xs.tail + decode ys.tail + z.2.toNat) := by
  have h (x y c : Bool) :
      x.toNat + y.toNat + c.toNat = (fullAdder x y c).1.toNat + 2*(fullAdder x y c).2.toNat := by
    cases x <;> cases y <;> cases c <;> decide
  dsimp only
  rw [decode_step xs, decode_step ys]
  have := h (xs.headD false) (ys.headD false) c
  omega

/-- The bit lengths of both inputs and the value of the exact sum
control the work and the output length. -/
theorem plus_spec (L : Nat) (xs ys : Tape) (c : Bool)
    (hx : xs.length ≤ L) (hy : ys.length ≤ L) (hs : decode xs + decode ys + c.toNat < 2^L) :
    decode (plus xs ys c).1 = decode xs + decode ys + c.toNat ∧
    (plus xs ys c).1.length ≤ L ∧ (plus xs ys c).2 ≤ 16*L + 4 := by
  induction L generalizing xs ys c with
  | zero =>
    have he := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)
    have hf := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hy)
    subst xs ys
    cases c <;> simp [plus, finish, decode] at *
  | succ L ih =>
    by_cases he : xs = [] ∧ ys = []
    · obtain ⟨rfl,rfl⟩ := he
      cases c <;> simp [plus, finish, decode] <;> omega
    let z := fullAdder (xs.headD false) (ys.headD false) c
    have hv := plus_value_step xs ys c
    rw [Nat.pow_succ] at hs
    have ht : decode xs.tail + decode ys.tail + z.2.toNat < 2^L := by
      dsimp only [z] at *
      omega
    obtain ⟨hv',hl,hc⟩ := ih xs.tail ys.tail z.2
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega) ht
    rw [plus_step _ _ _ he]
    dsimp only [z] at hv' hl hc ⊢
    rw [decode, List.length_cons, hv']
    exact ⟨hv.symm, Nat.succ_le_succ hl, by omega⟩

theorem plus_word {xs ys : Tape} {x y : Nat} (hx : Word xs x) (hy : Word ys y) (c : Bool) :
    Word (plus xs ys c).1 (x+y+c.toNat) ∧
    (plus xs ys c).2 ≤ 16*bits (x+y+c.toNat) + 4 := by
  have hx' := Nat.le_trans hx.length_le (bits_mono (show x ≤ x+y+c.toNat by omega))
  have hy' := Nat.le_trans hy.length_le (bits_mono (show y ≤ x+y+c.toNat by omega))
  have he := plus_spec _ xs ys c hx' hy' (by rw [hx.value, hy.value]; exact lt_capacity _)
  rw [hx.value, hy.value] at he
  exact ⟨⟨he.1, he.2.1⟩, he.2.2⟩

theorem plus_nonempty (xs ys : Tape) (c : Bool) (hy : ys ≠ []) : (plus xs ys c).1 ≠ [] := by
  rw [plus_step _ _ _ (fun e => hy e.2)]
  exact List.cons_ne_nil _ _

end HookLean.Input
