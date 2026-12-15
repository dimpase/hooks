import HookLean.BitStream

/-!
# Programs on a single input string

The wrappers read two or three partitions in sequence. They add
the costs of the reader and writer to the original program charge.
The returned bit string includes every output delimiter.
-/

namespace HookLean.BitStream
open Packed.Bits TreeWork BitModel

def two (x y : Axis) := partition x ++ partition y
def three (x y z : Axis) := partition x ++ two y z

def answers (ns : List Nat) := code (ns.map Binary.digits)

def values (t : Tape) := (scan t).words.map Input.decode

theorem read_answers (ns : List Nat) : values (answers ns) = ns := by
  simp [values, answers, read_code, List.map_map, Function.comp_def, Binary.digits_decode]

private theorem last_partition (x : Axis) :
    readPartition (partition x) = (x,[],price x) := by
  simpa only [List.append_nil] using read_partition x []

abbrev Solver := Axis → Axis → Axis → Tape × Nat

def run (f : Solver) (t : Tape) : Tape × Nat :=
  let (x,r,c) := readPartition t
  let (y,s,d) := readPartition r
  let (z,_,e) := readPartition s
  let v := f x y z
  let w := write [v.1]
  (w.1,c+d+e+v.2+w.2)

def single := run Binary.single
def fast (f : BinaryWord.Multiplier) := run (Binary.fast f)

def hooks (t : Tape) : Tape × Nat :=
  let (x,r,c) := readPartition t
  let (y,_,d) := readPartition r
  let v := Binary.hooks x y
  let w := write v.1
  (w.1,c+d+v.2+w.2)

theorem run_three (f : Solver) (x y z : Axis) :
    run f (three x y z) =
      let v := f x y z
      (code [v.1],price x + price y + price z + v.2 + (write [v.1]).2) := by
  simp only [run,three,two,read_partition,last_partition,code]

theorem hooks_two (x y : Axis) :
    hooks (two x y) =
      let v := Binary.hooks x y
      (code v.1,price x + price y + v.2 + (write v.1).2) := by
  simp only [hooks,two,read_partition,last_partition,code]

/-- The additional linear terms cover all delimiters and the factor
nine covers computing a digit and writing it with its tag. -/
def rate (k K : Nat) := 3*(36*k+8) + 9*K + 16

theorem rate_rank {f : Nat → Nat} (h : RankBound f) :
    RankBound (fun k => rate k (f k)) :=
  (((RankBound.const 3).mul (((RankBound.const 36).mul RankBound.self).add
    (RankBound.const 8))).add ((RankBound.const 9).mul h)).add (RankBound.const 16)

variable {n k K T : Nat} {x y z : Axis}

def Fits (k n : Nat) (x : Axis) := price x ≤ (36*k+8)*bits n

private theorem bound (t l a b c v : Nat) (ws : List Tape)
    (ha : a ≤ (36*k+8)*t) (hb : b ≤ (36*k+8)*t) (hc : c ≤ (36*k+8)*t)
    (hw : Binary.outputSize ws ≤ v) (hl : ws.length = l) (hv : v ≤ K*T)
    (ht : t ≤ T) (hp : 0 < T) (hs : l ≤ T) :
    a+b+c+v+(write ws).2 ≤ rate k K * T := by
  have hm := Nat.mul_le_mul_left (36*k+8) ht
  rw [(write_spec ws).2, (write_spec ws).1, hl, rate, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc 3, Nat.mul_assoc 9]
  omega

theorem run_bound (f : Solver) (hx : Fits k n x) (hy : Fits k n y) (hz : Fits k n z)
    (hw : (f x y z).1.length ≤ (f x y z).2)
    (hv : (f x y z).2 ≤ K*T) (ht : bits n ≤ T) :
    (run f (three x y z)).2 ≤ rate k K * T := by
  rw [run_three]
  have hp : 0 < T := Nat.lt_of_lt_of_le (show 0 < bits n from Nat.succ_pos _) ht
  exact bound (bits n) 1 _ _ _ _ [(f x y z).1] hx hy hz hw rfl hv ht hp hp

theorem hooks_bound (hx : Fits k n x) (hy : Fits k n y)
    (hv : (Binary.hooks x y).2 ≤ K*(n*bits n))
    (hl : (Binary.hooks x y).1.length = n) (hn : 0 < n) :
    (hooks (two x y)).2 ≤ rate k K * (n*bits n) := by
  rw [hooks_two]
  have hp : 0 < bits n := Nat.succ_pos _
  have h := bound (bits n) n _ _ 0 _ _ hx hy (Nat.zero_le _)
    (Binary.output_le x y) hl hv (Nat.le_mul_of_pos_left _ hn) (Nat.mul_pos hn hp)
    (Nat.le_mul_of_pos_right _ hp)
  exact h

theorem digits_le (P : Binary.Program BinaryWord.Word) (x y z : Axis) :
    (Binary.run P Output.format x y z).1.length ≤ (Binary.run P Output.format x y z).2 :=
  Nat.le_trans (Binary.format_le _) (Nat.le_add_left _ _)

/-- An upper bound on the price also bounds the physical output length. -/
theorem written_run (f : Solver) (x y z : Axis) :
    (run f (three x y z)).1.length ≤ (run f (three x y z)).2 := by
  rw [run_three]
  dsimp only
  rw [(write_spec _).2]
  omega

theorem written_hooks (x y : Axis) :
    (hooks (two x y)).1.length ≤ (hooks (two x y)).2 := by
  rw [hooks_two]
  dsimp only
  rw [(write_spec _).2]
  omega

end HookLean.BitStream
