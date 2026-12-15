import HookLean.BinaryFast
import HookLean.PackedBitTape
import HookLean.Input
import HookLean.Output

/-!
# Binary algorithms from ordinary Frobenius coordinates

Each routine takes lists of pairs of finite, low-bit-first tapes. It
obtains the rank bound from the lengths and computes the binary size from
the first axis. Every answer has its usual unsigned digits, with one bit
for zero. The second component is the charge in the indexed bit model.
No integer coordinate, size, bit width or rank is supplied separately.
-/

namespace HookLean.Binary
open Packed.Bits BitModel TreeWork

/-- Read the lengths of the three input lists. One is a lower bound
so that a carry alphabet exists even for empty data. -/
def bound (a b c : Axis) := max 1 (max a.length (max b.length c.length))

theorem positive (a b c : Axis) : 0 < bound a b c := Nat.le_max_left ..

/-- Three spine traversals, counters, comparisons and control.
Allow sixteen operations per counter bit and position, using at
most k+1 bits for each length in the rank scan. -/
def scanCost (k : Nat) := 16*(k+1)^2

abbrev Program (α : Type) := (k : Nat) → 0 < k → Input.Prepared → α × Nat

def run {α β : Type} (program : Program α) (emit : α → β × Nat)
    (a b c : Axis) : β × Nat :=
  let k := bound a b c
  let p := Input.normalize a b c
  let x := program k (positive a b c) p.1
  let y := emit x.1
  (y.1, scanCost k + p.2 + x.2 + y.2)

def direct : Program BinaryWord.Word := fun k _ p =>
  binarySingleTape k p.a p.b p.c p.size

def product (f : BinaryWord.Multiplier) : Program BinaryWord.Word := fun k hk p =>
  binaryFastTape f k hk p.a p.b p.c p.size

def batch : Program (List BinaryWord.Word) := fun k _ p =>
  binaryHooksTape k p.a p.b p.size

/-- One coefficient, with additions and subtractions on the counts. -/
def single (a b c : Axis) := run direct Output.format a b c

/-- One coefficient, with a balanced product of digit matrices. -/
def fast (f : BinaryWord.Multiplier) (a b c : Axis) :=
  run (product f) Output.format a b c

/-- All hook coefficients in order of increasing leg length. -/
def hooks (a b : Axis) := run batch Output.formatList a b []

def digits (n : Nat) := encode (bits n) n

/-- The rank factor for the two input passes and the output pass. -/
def overhead (k : Nat) :=
  scanCost k + Input.factor k + 2*Output.factor*(base k+1)

theorem overhead_rank : RankBound overhead :=
  (((RankBound.const 16).mul ((RankBound.self.add (RankBound.const 1)).pow 2)).add
    Input.factor_rank).add ((RankBound.const _).mul (base_rank.add (RankBound.const 1)))

theorem uniform (C : Nat) : ∃ A : Nat, ∀ k : Nat, 0 < k →
    let K := 2^(A*(k*bits k))
    overhead k + singleFactor k ≤ K ∧ overhead k + binaryFactor C k ≤ K ∧
      overhead k + listFactor k ≤ K := by
  obtain ⟨A,hA⟩ := ((overhead_rank.add single_rank).add (binary_rank C)).add list_rank
  refine ⟨A,fun k hk => ?_⟩
  have h := hA k hk
  dsimp only at h ⊢
  omega

theorem lengths {xs : Axis} {a : Paired.Axis} (h : Input.Represents xs a) :
    xs.length = a.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg Nat.succ ih

theorem bounds {k : Nat} {xs ys zs : Axis} {a b c : Paired.Axis}
    (hx : Input.Represents xs a) (hy : Input.Represents ys b) (hz : Input.Represents zs c)
    (hk : 0 < k) (ha : a.length ≤ k) (hb : b.length ≤ k) (hc : c.length ≤ k) :
    let j := bound xs ys zs
    a.length ≤ j ∧ b.length ≤ j ∧ c.length ≤ j ∧ j ≤ k := by
  dsimp only [bound]
  rw [lengths hx, lengths hy, lengths hz]
  omega

def ready (n : Nat) (a b c : Paired.Axis) : Input.Prepared :=
  ⟨digits n, encodeAxis (bits n) a, encodeAxis (bits n) b, encodeAxis (bits n) c⟩

theorem direct_eq (k : Nat) (hk : 0 < k) (n : Nat) (a b c : Paired.Axis) :
    direct k hk (ready n a b c) = binarySingle k (encodeAxis (bits n) a)
      (encodeAxis (bits n) b) (encodeAxis (bits n) c) n :=
  binarySingleTape_eq k _ _ _ n

theorem product_eq (f : BinaryWord.Multiplier) (k : Nat) (hk : 0 < k)
    (n : Nat) (a b c : Paired.Axis) :
    product f k hk (ready n a b c) = binaryFast f k hk (encodeAxis (bits n) a)
      (encodeAxis (bits n) b) (encodeAxis (bits n) c) n :=
  binaryFastTape_eq f k hk _ _ _ n

theorem batch_eq (k : Nat) (hk : 0 < k) (n : Nat) (a b : Paired.Axis) :
    batch k hk (ready n a b []) = binaryHooks k (encodeAxis (bits n) a)
      (encodeAxis (bits n) b) n := binaryHooksTape_eq k _ _ n

/-- All ordinary presentations, including either encoding of zero,
give exactly the same prepared input. -/
structure Valid (xs ys zs : Axis) (a b c : Paired.Axis) (n : Nat) : Prop where
  x : Input.Represents xs a
  y : Input.Represents ys b
  z : Input.Represents zs c
  size : Paired.size a = n
  second : Paired.size b ≤ n
  third : Paired.size c ≤ n

variable {xs ys zs : Axis} {a b c : Paired.Axis} {n k : Nat}

theorem Valid.dm (h : Valid xs ys zs a b c n) :
    let j := bound xs ys zs
    a.length ≤ j ∧ b.length ≤ j ∧ c.length ≤ j := by
  dsimp only [bound]
  rw [lengths h.x, lengths h.y, lengths h.z]
  omega

theorem Valid.normalize (h : Valid xs ys zs a b c n) :
    (Input.normalize xs ys zs).1 = ready n a b c ∧
    (Input.normalize xs ys zs).2 ≤ Input.factor (bound xs ys zs) * bits n := by
  have p := Input.normalize_spec _ n h.x h.y h.z h.size h.second h.third
    h.dm.1 h.dm.2.1 h.dm.2.2
  exact ⟨p.1, p.2.1⟩

theorem run_value {α β : Type} (program : Program α) (emit : α → β × Nat)
    (h : Valid xs ys zs a b c n) :
    (run program emit xs ys zs).1 =
      (emit (program _ (positive xs ys zs) (ready n a b c)).1).1 := by
  simp only [run, h.normalize.1]

private theorem width_le (k n : Nat) :
    OutputBound.width k n + 1 ≤ (base k + 1)*bits n := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (covers_output ..) (Nat.succ_pos _)

theorem emit_single (k n x T : Nat) (hw : bits x ≤ OutputBound.width k n)
    (ht : bits n ≤ T) :
    let z := Output.format (BinaryWord.encode (OutputBound.width k n) (x : Int))
    z.1 = digits x ∧ z.2 ≤ 2*Output.factor*(base k+1)*T := by
  obtain ⟨hx,hc⟩ := Output.format_correct _ x hw
  refine ⟨hx,Nat.le_trans hc ?_⟩
  rw [Nat.mul_assoc (2*Output.factor)]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_trans (width_le k n) (Nat.mul_le_mul_left _ ht))

theorem emit_list (k n : Nat) (v : List Nat) (hn : 0 < n) (hl : v.length = n)
    (hw : ∀ x ∈ v, bits x ≤ OutputBound.width k n) :
    let z := Output.formatList (v.map fun x : Nat => BinaryWord.encode (OutputBound.width k n) (x : Int))
    z.1 = v.map digits ∧ z.2 ≤ 2*Output.factor*(base k+1)*(n*bits n) := by
  obtain ⟨hx,hc⟩ := Output.formatList_correct _ _ hw
  refine ⟨hx,Nat.le_trans hc ?_⟩
  rw [hl, Nat.mul_assoc (2*Output.factor), Nat.mul_left_comm (base k+1),
    ← Nat.mul_assoc, Nat.mul_right_comm 2 Output.factor n]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (width_le k n)

theorem run_le {α β : Type} (program : Program α) (emit : α → β × Nat)
    (h : Valid xs ys zs a b c n) {F T : Nat} (ht : bits n ≤ T)
    (hp : (program _ (positive xs ys zs) (ready n a b c)).2 ≤ F*T)
    (he : (emit (program _ (positive xs ys zs) (ready n a b c)).1).2 ≤
      2*Output.factor*(base (bound xs ys zs)+1)*T) :
    (run program emit xs ys zs).2 ≤ (overhead (bound xs ys zs) + F)*T := by
  let j := bound xs ys zs
  have h₁ := Nat.le_mul_of_pos_right (scanCost j) (Nat.lt_of_lt_of_le (Nat.succ_pos _) ht)
  have h₂ := Nat.le_trans h.normalize.2 (Nat.mul_le_mul_left _ ht)
  dsimp only [run,overhead]
  rw [h.normalize.1, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_right_comm _ _ (F*T)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h₁ h₂) hp) he

theorem exp_mono (A : Nat) {j k : Nat} (hj : j ≤ k) :
    2^(A*(j*bits j)) ≤ 2^(A*(k*bits k)) :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.mul_le_mul hj (Input.bits_mono hj)))

end HookLean.Binary
