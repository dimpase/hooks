import HookLean.DenseRun

/-!
# Target preparation for the fast algorithm

Make one array of right-hand sides per permutation triple. A parity
selection queries a single indexed bit of each target. The construction
uses no division of a full-length target at every digit in the cost model.
-/

namespace HookLean.Packed
open Dense Carry
variable {m : Nat}

/-- Tabulate the coordinates before producing the sequence of matrices. -/
def cached (b : Vec m) : Vec m :=
  let cells := Array.ofFn b
  fun i => cells[i.val]?.getD 0

theorem cached_eq (b : Vec m) : cached b = b := by
  funext i
  simp only [cached, Array.getElem?_ofFn, dite_eq_left i.isLt, Option.getD_some]

/-- Reading a bit of a padded input coordinate gives the small target
used by `finish` at position zero. -/
def digitVec (b : Vec m) (j : Nat) : Vec m := fun i => ((b i).testBit j).toNat

theorem pick_digitVec (b : Vec m) (j : Nat) (c : Vec m) :
    pick (digitVec b j) 0 c = pick b j c := by
  funext i
  simp [pick, digit, digitVec, Nat.toNat_testBit]

variable (p : Prices) (D : Nat) (A : List (Column m)) (b : Vec m) (j : Nat)

/-- The charge for a pick includes reading the indexed target bits. -/
def meterDigit (T : Array Int) : Array Int × Nat :=
  let temp := meterPrepare p D (active A j) T
  let out := meterFinish p D (digitVec b j) 0 temp.1
  (out.1, temp.2 + out.2 + A.length * p.filter + p.node)

theorem meterDigit_result (T : Array Int) :
    (meterDigit p D A b j T).1 = step D A b j T := by
  simp only [meterDigit, meterFinish_result, meterPrepare_result, step, finish, pick_digitVec]

theorem meterDigit_le (hd : 0 < D) (T : Array Int) :
    (meterDigit p D A b j T).2 ≤ (2*D)^m * p.parent A.length :=
  parent_estimate p D hd m A.length (G := 0) (prepare_active_le p D A j T)
    (meterFinish_le p D (digitVec b j) 0 _) (Nat.zero_le _)

/-- Any intermediate column during the construction of a leaf fits in
the rank-dependent width, irrespective of the total input length. -/
theorem basis_scan_width (w : Vec m) (vs : List (Column m)) (hvs : vs.length ≤ A.length)
    (i : Nat) :
    signedBits ((prepare D vs (store D (Products.unitAt w)))[i]?.getD 0) ≤ A.length + 2 := by
  have h : Bounded 1 (store D (Products.unitAt w)) := by
    apply store_bound
    intro u
    rw [Products.unitAt]
    split <;> decide
  have ht := read_bound (prepare_bound h D vs) i
  rw [Nat.one_mul] at ht
  exact Nat.le_trans (Dense.bits_le ht) (Nat.add_le_add_right hvs 2)

end HookLean.Packed
