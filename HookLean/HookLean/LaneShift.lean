import HookLean.LaneMask

/-!
# Signed column updates on packed keys

The domain of a hash table is fixed for the whole computation. Its
subtype proof disappears at runtime. The specification requires
agreement only on the smaller box of the current digit.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat}

def Valid (b : Vec m) (k : Nat) := ∃ x, Inside b x ∧ pack b x = k
abbrev Key (b : Vec m) := {k // Valid b k}

/-- Mix all the 64-bit chunks. The standard hash of a natural number
only uses its low chunk, which can leave entire rows invisible. -/
def hashFields (x : Nat) : UInt64 :=
  if _h : x < 2^64 then x.toUInt64 * 0x9e3779b97f4a7c15
  else mixHash (hashFields (x / 2^64)) x.toUInt64
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

scoped instance {b : Vec m} : Hashable (Key b) := ⟨fun k => hashFields k.val⟩

abbrev States (b : Vec m) := Counts (Key b)

variable {b x cap v w : Vec m}

def key (x : Vec m) (h : Inside b x) : Key b := ⟨pack b x, x, h, rfl⟩

theorem key_eq {hx : Inside b x} {hw : Inside b w} :
    key x hx = key w hw ↔ ∀ i, x i = w i := by
  rw [Subtype.ext_iff]
  exact pack_eq (fits hx) (fits hw)

theorem represent (k : Key b) : ∃ x, ∃ h : Inside b x, k = key x h := by
  obtain ⟨x, hx, he⟩ := k.property
  exact ⟨x, hx, Subtype.ext he.symm⟩

theorem within (hc : Inside b cap) (hw : Inside cap w) : Inside b w :=
  fun i => Nat.le_trans (hw i) (hc i)

def Agrees (cap : Vec m) (T : States b) (W : Table m) : Prop :=
  ∀ w, Inside cap w → ∀ hw : Inside b w, T.getD (key w hw) 0 = W w

theorem zero_inside (b : Vec m) : Inside b zero := fun _ => Nat.zero_le _

def initial (b : Vec m) : States b :=
  (∅ : States b).insert (key zero (zero_inside b)) 1

theorem initial_agrees (b cap : Vec m) : Agrees cap (initial b) start := by
  intro w _ hw
  simp only [initial, HashMap.getD_insert, HashMap.getD_empty, beq_iff_eq,
    key_eq, zero, start, eq_comm (a := (0 : Nat))]

structure Increment (b : Vec m) where
  offset : Nat
  mask : Nat
  add : Nat
  valid : ∀ k : Key b, (k.val + offset) &&& mask = 0 → Valid b (k.val + add)

def shift (p : Increment b) (k : Key b) : Option (Key b) :=
  if hs : (k.val + p.offset) &&& p.mask = 0 then some ⟨k.val + p.add, p.valid k hs⟩ else none

/-- Precompute the bias, guard mask and increment once per column. -/
@[noinline] def increment (hc : Inside b cap) (hv : Inside cap v) : Increment b :=
  .mk (pack b (bias b cap v)) (guards b) (pack b v) (by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := represent k
    exact ⟨_, within hc ((guard_eq hc hv hx).mp hk), (pack_add _ _ _).symm⟩)

theorem shift_eq (hc : Inside b cap) (hv : Inside cap v)
    (hx : Inside b x) (hw : Inside cap w) :
    shift (increment hc hv) (key x hx) = some (key w (within hc hw)) ↔
      ∀ i, x i + v i = w i := by
  unfold shift increment
  split
  · next h =>
    have hf := within hc ((guard_eq hc hv hx).mp h)
    rw [Option.some.injEq, Subtype.ext_iff]
    change pack b x + pack b v = pack b w ↔ _
    rw [pack_add]
    exact pack_eq (fits hf) (fits (within hc hw))
  · next h =>
    refine iff_of_false (by simp) (fun he => h ((guard_eq hc hv hx).mpr ?_))
    exact fun i => Nat.le_trans (Nat.le_of_eq (he i)) (hw i)

def prepare (hc : Inside b cap) (v : Column m) : Option (Increment b) :=
  if hv : ∀ i, v.coeff i ≤ cap i then some (increment hc hv) else none

def step (p : Option (Increment b)) (s : Int) (T : States b) : States b :=
  match p with
  | none => T
  | some inc => transport (shift inc) s T T

theorem step_agrees {T : States b} {W : Table m} (hc : Inside b cap) (v : Column m)
    (P : Vec m → Prop) (h : ∀ x, Inside cap x → P x →
      ∀ hx : Inside b x, T.getD (key x hx) 0 = W x)
    (hw : Inside cap w) (hb : Inside b w) (hp : P w)
    (hd : P (fun i => w i - v.coeff i)) :
    (step (prepare hc v) v.sign T).getD (key w hb) 0 = update 1 v W w := by
  simp only [prepare, update, Nat.one_mul]
  by_cases hv : ∀ i, v.coeff i ≤ w i
  · have hv' : ∀ i, v.coeff i ≤ cap i := fun i => Nat.le_trans (hv i) (hw i)
    have hu : Inside cap (fun i => w i - v.coeff i) :=
      fun i => Nat.le_trans (Nat.sub_le _ _) (hw i)
    rw [dite_eq_left hv', step, ite_eq_left hv, transport_hit _ _ _ _ _ (key _ (within hc hu)),
      h _ hw hp, h _ hu hd]
    intro k
    obtain ⟨x,hx,rfl⟩ := represent k
    rw [shift_eq hc hv' hx hw, key_eq]
    exact forall_congr' fun i => by have := hv i; omega
  · rw [ite_eq_right hv, Int.add_zero]
    split
    · next hv' =>
      rw [step, transport_miss, h _ hw hp]
      intro k
      obtain ⟨x,hx,rfl⟩ := represent k
      intro he
      have hi := (shift_eq hc hv' hx hw).mp he
      exact hv fun i => by have := hi i; omega
    · exact h _ hw hp hb

end HookLean.Sparse.Lanes
