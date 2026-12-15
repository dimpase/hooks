import HookLean.Dense
import HookLean.PackedWork
import HookLean.PlanWork

/-!
# A bit-charge model for the stored algorithms

The units of the model are operations on binary strings and tables.
The uniform budget covers a coordinate scan, base conversion at a
quadratic price in the address width, and reading, writing or adding
signed integers. The allowance for a read covers sequential scans of
the local carry tables and matrices. The target stream supplies
one column per digit, with a binary counter. At a product node we charge
the multiplication separately from the access and accumulation budget.

This is a model for the algorithms, independent of the representation
of `Nat`, arrays and lists inside the Lean runtime.
-/

namespace HookLean.BitModel
open Dense TreeWork Paired

/-- Enough bits to address a temporary table, or an index in the plan list. -/
def addressBits (k : Nat) := 24*k + bits k*(15*k) + 1

theorem temporary_address {d e f k : Nat} (hk : 0 < k)
    (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) {i : Nat}
    (hi : i < (2*(8*k^2))^(2*(d+e+f))) : bits i ≤ addressBits k := by
  have h := StateBound.temporary_rank_factor d e f k hk hd he hf
  have hp := Nat.mul_pos (Nat.mul_pos (fact_pos d) (fact_pos e)) (fact_pos f)
  have h' := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.le_mul_of_pos_left _ hp) h)
  have hw := Dense.bits_le (x := (i : Int)) h'
  change i.log2 + 2 ≤ _ at hw
  unfold addressBits bits
  omega

theorem plan_address {d e f k : Nat} (hk : 0 < k)
    (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) {i : Nat}
    (hi : i < fact d * fact e * fact f) : bits i ≤ addressBits k := by
  have h := StateBound.temporary_rank_factor d e f k hk hd he hf
  have hp := temporary_pos _ (StateBound.width_pos hk) (2*(d+e+f))
  have h' := Nat.le_trans (Nat.le_of_lt hi) (Nat.le_trans (Nat.le_mul_of_pos_right _ hp) h)
  have hw := Dense.bits_le (x := (i : Int)) h'
  change i.log2 + 2 ≤ _ at hw
  unfold addressBits bits
  omega

namespace Index

/-- One block visit with a binary counter and allowance for a return pass. -/
def stride (W r : Nat) := 12*W + 4*r + 8

/-- A full scan through up to `2^W` blocks. A block may be a whole
matrix column. Multiply by the precision to allow for its word lengths. -/
def passCost (W : Nat) := 2^W * stride (W+1) (2^W)

/-- Two matrix reads, each with a column and a row, and enough slack
to count even a zero-width word. -/
def scanRate (W : Nat) := 8*passCost W

theorem scanRate_mono {W V : Nat} (h : W ≤ V) : scanRate W ≤ scanRate V := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) h
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul hp (by unfold stride; omega)

end Index

/-- The first term charges index operations for at most `6k` coordinates,
allowing repeated digit decoding. The second charges signed data movement,
phase evaluation and additions. The constant is a choice of cost units. -/
def localBase (k : Nat) :=
  32 * ((6*k+1)^2 * (addressBits k+1)^2 + (6*k+1)*(OutputBound.rate k+2))

/-- A constant number of local operations suffices per state for the
ordered carry scans, including both parity selections from a parent. -/
def base (k : Nat) := 16*localBase k

theorem localBase_le (k : Nat) : localBase k ≤ base k :=
  Nat.le_mul_of_pos_left _ (by decide : 0 < 16)

/-- Arbitrary accesses to products of matrices have a separate price.
This extra factor does not enter the direct or the hook-list algorithms. -/
def leafBase (k : Nat) := base k + Index.scanRate (addressBits k)

theorem base_le_leafBase (k : Nat) : base k ≤ leafBase k := Nat.le_add_right _ _

/-- Common budget for a vector or list operation on full-width counts. -/
def word (k n : Nat) := base k * bits n

theorem covers_output (k n : Nat) : OutputBound.width k n ≤ word k n := by
  have h₁ := Nat.le_mul_of_pos_left (OutputBound.rate k+2) (show 0 < 6*k+1 by omega)
  apply Nat.mul_le_mul_right
  apply Nat.le_trans _ (localBase_le k)
  unfold localBase
  omega

/-- A digit matrix uses the rank-dependent count width and a target
position counter with at most `bits L` bits. -/
def leafWord (k n : Nat) := leafBase k * bits (bits n)

def uniform (u : Nat) : Prices where
  read := u
  write := u
  state := u
  guard := u
  add := u
  sub := u
  pick := u
  filter := u
  node := u
  sign := u
  phase := u
  emit := u

theorem uniform_bound (u : Nat) : (uniform u).Bounded u := by
  simp only [Prices.Bounded, uniform, Nat.le_refl, and_self]

/-- An internal multiply-accumulate pays for one multiplication, operand
reads, the signed addition, a store, and block bookkeeping. The latter
costs are budgeted at `base k * s * bits s` at precision `s`. -/
def internal (mulPrice : Nat → Nat) (k s : Nat) :=
  mulPrice s + base k * s * bits s

/-- Only the multiplication needs an external price bound. -/
theorem internal_fast {mulPrice : Nat → Nat} {C : Nat} (h : Fast mulPrice C) (k : Nat) :
    Fast (internal mulPrice k) (C + base k) := by
  intro s hs
  rw [internal, Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add_right (h s hs) _

/-- Upper budget for enumeration, construction of the paired equations
and preparation of the binary targets, divided by the input bit length. -/
def setupFactor (k : Nat) := k^(3*k) * PlanWork.budget k * base k

def singleFactor (k : Nat) :=
  setupFactor k + rankFactor k * (9*(8*k^3+3*k)+39) * base k

def listFactor (k : Nat) :=
  setupFactor k + (1 + rankFactor k * (18*(8*k^3+3*k)+66)) * base k

/-- The setup terms are separate from prices for processing the tables. -/
def single (k : Nat) (a b c : Axis) (n : Nat) : Int × Nat :=
  let v := meterSignedFormula (uniform (word k n)) k a b c n
  (v.1, PlanWork.setup a b c * word k n + v.2)

def hooks (k : Nat) (a b : Axis) (n : Nat) : List Int × Nat :=
  let v := meterAllHooks (uniform (word k n)) k a b n
  (v.1, PlanWork.hookSetup a b * word k n + v.2)

theorem single_result (k : Nat) (a b c : Axis) (n : Nat) :
    (single k a b c n).1 = Dense.signedFormula k a b c n :=
  meterSignedFormula_result ..

theorem hooks_result (k : Nat) (a b : Axis) (n : Nat) :
    (hooks k a b n).1 = Dense.allHooks k a b n :=
  meterAllHooks_result ..

variable (k : Nat) (hk : 0 < k) (a b c : Axis)
variable (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat)

include hk hd he hf in
theorem setup_le :
    PlanWork.setup a b c * word k n ≤ setupFactor k * bits n := by
  rw [word, setupFactor, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (PlanWork.setup_le a b c hk hd he hf))

include hk hd he hf in
theorem single_le : (single k a b c n).2 ≤ singleFactor k * (bits n)^2 := by
  rw [single, singleFactor, Nat.add_mul]
  refine Nat.add_le_add (Nat.le_trans (setup_le k hk a b c hd he hf n)
    (Nat.mul_le_mul_left _ ?_)) ?_
  · rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  · apply Nat.le_trans (meterSignedFormula_uniform _ _ (uniform_bound _) k hk a b c hd he hf n)
    unfold word bits
    rw [Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)

include hk hd he in
theorem hooks_le (hn : n ≠ 0) : (hooks k a b n).2 ≤ listFactor k * n * bits n := by
  rw [hooks, listFactor, Nat.add_mul, Nat.add_mul]
  refine Nat.add_le_add ?_ ?_
  · rw [word, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_trans (Nat.mul_le_mul_right _
      (PlanWork.hookSetup_le a b hk hd he)) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)))
  · apply Nat.le_trans (meterAllHooks_uniform _ _ (uniform_bound _) k hk a b hd he n hn)
    unfold word
    exact Nat.le_of_eq (by ac_rfl)

end HookLean.BitModel
