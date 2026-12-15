import HookLean.BitMachine

/-!
# An ordinary unsigned multiplication hypothesis suffices

The hypothesis concerns the product of two natural numbers in binary
and counts the actual transitions of one fixed machine. It makes no
reference to signed words, price functions, partitions or carry tables.
The implementation wraps this machine with the low-half projection.
-/

namespace HookLean.BitMachine.Machine
open TreeWork BinaryWord

variable (M : Machine)

/-- The fixed multiplier is given two s-bit natural numbers, with
padding by high zeros. At halt the 2s cells starting at the output head
contain their ordinary product. The order is least significant bit first. -/
def Multiplies (time : Nat → Nat) : Prop :=
  ∀ s : Nat, 0 < s → ∀ x y : Nat, x < 2^s → y < 2^s →
    ∃ t z, M.Halts (M.start (Packed.Bits.encode s x) (Packed.Bits.encode s y)) t z ∧
      t ≤ time s ∧ Input.decode (M.answer s z) = x*y

def Fast (C : Nat) := M.Multiplies (fun s => C*s*bits s)

/-- A step allowance includes one finite-control transition and
per-tape symbol transfers and motion. It depends on the machine alone. -/
def stepPrice := 1 + 6*(M.extra+3)

/-- Charge the tested halting transition too. Loading two inputs and
copying the full output involve four passes of s cells, each paying for
reading, writing and movement of the two heads. -/
def charge (s t : Nat) := M.stepPrice * (t+1) + 16*s

def unsigned (time : Nat → Nat) : Multiplier := fun s a b =>
  let r := M.run (time s) (M.start a b)
  (M.answer s r.1, M.charge s r.2)

theorem charge_mono (s : Nat) {t u : Nat} (h : t ≤ u) : M.charge s t ≤ M.charge s u :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ h)) _

theorem unsigned_le (time : Nat → Nat) (s : Nat) (a b : Word) :
    (M.unsigned time s a b).2 ≤ M.charge s (time s) :=
  M.charge_mono s (M.run_le _ _)

variable {M} {time : Nat → Nat} {C : Nat}

theorem Multiplies.unsigned_contract (h : M.Multiplies time) :
    UnsignedContract (M.unsigned time) (fun s => M.charge s (time s)) := by
  intro s hs a b ha hb
  obtain ⟨t,z,hz,ht,hv⟩ := h s hs (Input.decode a) (Input.decode b)
    (by rw [← ha]; exact Input.decode_bound a) (by rw [← hb]; exact Input.decode_bound b)
  rw [show Packed.Bits.encode s (Input.decode a) = a by rw [← ha, Input.encode_decode],
    show Packed.Bits.encode s (Input.decode b) = b by rw [← hb, Input.encode_decode]] at hz
  dsimp only [unsigned]
  rw [hz.run_eq ht]
  exact ⟨output_length ..,hv,M.charge_mono s ht⟩

/-- No condition on the runtime bound is needed for correctness. -/
theorem Multiplies.contract (h : M.Multiplies time) :
    Contract (lowHalf (M.unsigned time)) (fun s => M.charge s (time s) + 4*s) :=
  lowHalf_contract h.unsigned_contract

def rate (M : Machine) (C : Nat) := M.stepPrice*(C+1)+16

def product (M : Machine) (C : Nat) : Multiplier :=
  lowHalf (M.unsigned (fun s => C*s*bits s))

theorem Fast.unsigned_fast (h : M.Fast C) :
    UnsignedContract (M.unsigned (fun s => C*s*bits s)) (fun s => M.rate C*s*bits s) := by
  intro s hs a b ha hb
  obtain ⟨hl,hv,hc⟩ := Multiplies.unsigned_contract h s hs a b ha hb
  refine ⟨hl,hv,Nat.le_trans hc ?_⟩
  dsimp only [charge, rate]
  have hb' : 0 < bits s := Nat.succ_pos _
  have h₁ : C*s*bits s + 1 ≤ (C+1)*s*bits s := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_pos hs hb') _
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc M.stepPrice, Nat.mul_assoc M.stepPrice]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h₁) (Nat.le_mul_of_pos_right _ hb')

theorem Fast.contract (h : M.Fast C) : FastMultiplier (M.product C) (M.rate C + 4) :=
  lowHalf_fast h.unsigned_fast

end HookLean.BitMachine.Machine
