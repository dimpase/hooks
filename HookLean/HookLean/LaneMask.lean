import HookLean.LaneWord

/-!
# One guard bit for every row sum

Adding the offset 2^d - 1 - cap + v to x sets bit d precisely when
x + v exceeds cap. The tested fields cannot overflow into their
neighbours. Masking the low bits selects the digit to be consumed.
-/

namespace HookLean.Sparse.Lanes
open Carry

variable {m : Nat}

private theorem high_bit {x d : Nat} (h : x < 2^(d+1)) :
    x &&& 2^d = 0 ↔ x < 2^d := by
  constructor
  · intro he
    apply Nat.lt_of_not_ge
    intro hn
    have hh := congrArg (fun a : Nat => a.testBit d) he
    simp [Nat.testBit_and, Nat.zero_testBit,
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn h] at hh
  · intro hx
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hj : d = j
    · subst j
      rw [Nat.testBit_lt_two_pow hx]
      rfl
    · simp [hj]

def bias (b cap v : Vec m) : Vec m :=
  fun i => flag (b i) - 1 - cap i + v i

def guards (b : Vec m) := pack b fun i => flag (b i)

theorem guard_eq {b cap v x : Vec m} (hc : Inside b cap)
    (hv : Inside cap v) (hx : Inside b x) :
    (pack b x + pack b (bias b cap v)) &&& guards b = 0 ↔
      Inside cap (fun i => x i + v i) := by
  have hf : Fits b (fun i => x i + bias b cap v i) := by
    intro i
    simp only [base_eq, bias]
    have := hc i
    have := hv i
    have := hx i
    have := flag_gt (b i)
    omega
  have hg : Fits b (fun i => flag (b i)) := fun i => flag_lt _
  have ha : Fits b (fun i => (x i + bias b cap v i) &&& flag (b i)) :=
    fun i => Nat.and_lt_two_pow _ (hg i)
  have hz : Fits b zero := fun i => base_pos _
  rw [guards, pack_add, pack_and hf hg, ← pack_zero b, pack_eq ha hz]
  apply forall_congr'
  intro i
  change (x i + bias b cap v i) &&& flag (b i) = 0 ↔ x i + v i ≤ cap i
  rw [flag, high_bit (hf i), ← flag]
  simp only [bias]
  have := hc i
  have := flag_gt (b i)
  omega

def low (b : Vec m) := pack b (fun _ => 1)

theorem low_eq {b x : Vec m} (hx : Inside b x) :
    pack b x &&& low b = pack b (fun i => x i % 2) := by
  have ho : Fits b (fun _ => 1) := by
    intro i
    change 1 < base (b i)
    have := flag_gt (b i)
    have := flag_lt (b i)
    omega
  simp only [low, pack_and (fits hx) ho, Nat.and_one_is_mod]

theorem split (b x : Vec m) :
    pack b x = pack b (fun i => x i % 2) + 2 * pack b (fun i => x i / 2) := by
  simp only [pack_twice, pack_add, Nat.mod_add_div]

end HookLean.Sparse.Lanes
