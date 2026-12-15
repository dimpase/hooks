import HookLean.UnsignedProduct

/-!
# A deterministic machine for the multiplication hypothesis

The transition depends on a finite control state and exactly one
symbol from each tape. Each head writes once and moves by at most
one cell. The alphabet consists of blank, zero and one. The machine
is fixed for all input lengths. This is just the model for a scalar
multiplier, separate from the indexed storage of the carry algorithms.
-/

namespace HookLean.BitMachine
open BinaryWord TreeWork

abbrev Symbol := Option Bool

inductive Move where
  | left
  | stay
  | right

structure Action where
  write : Symbol
  move : Move

/-- Nearest cells first on the left. On the right the first cell is
under the head. Beyond the stored support all cells are blank. -/
structure Tape where
  left : List Symbol
  right : List Symbol

def Tape.load (w : Word) : Tape := ⟨[],w.map some⟩

def Tape.head (x : Tape) := x.right.headD none

def Tape.perform (x : Tape) (a : Action) : Tape :=
  match a.move with
  | .left => ⟨x.left.tail, x.left.headD none :: a.write :: x.right.tail⟩
  | .stay => ⟨x.left, a.write :: x.right.tail⟩
  | .right => ⟨a.write :: x.left, x.right.tail⟩

/-- Read a fixed number of output cells from the head to the right,
interpreting blanks as zeros. -/
def output : Nat → List Symbol → Word
  | 0, _ => []
  | n+1, xs => (xs.headD none).getD false :: output n xs.tail

theorem output_length (n : Nat) (xs : List Symbol) : (output n xs).length = n := by
  induction n generalizing xs <;> simp [output, *]

theorem output_load (w : Word) : output w.length (Tape.load w).right = w := by
  induction w with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

/-- Two input tapes, one output tape, and a fixed number of work tapes.
The first state has index zero. A missing transition signals a halt. -/
structure Machine where
  extra : Nat
  states : Nat
  transition : Fin (states+1) → (Fin (extra+3) → Symbol) →
    Option (Fin (states+1) × (Fin (extra+3) → Action))

namespace Machine
variable (M : Machine)

structure Config where
  state : Fin (M.states+1)
  tape : Fin (M.extra+3) → Tape

def start (a b : Word) : M.Config :=
  ⟨⟨0, by omega⟩, fun i => Tape.load (if i.val = 0 then a else if i.val = 1 then b else [])⟩

def answer (s : Nat) (c : M.Config) : Word :=
  output (2*s) (c.tape ⟨2,by omega⟩).right

def step (c : M.Config) : Option M.Config := do
  let (q,a) ← M.transition c.state fun i => (c.tape i).head
  return ⟨q,fun i => (c.tape i).perform (a i)⟩

/-- Successful computations, indexed by the exact number of transitions. -/
inductive Halts : M.Config → Nat → M.Config → Prop
  | stop {c} (h : M.step c = none) : Halts c 0 c
  | next {c d z t} (h : M.step c = some d) (rest : Halts d t z) : Halts c (t+1) z

/-- A total evaluator, bounded by a clock. It reports the transitions
actually taken. The bound is used even on machines with no halting proof. -/
def run : Nat → M.Config → M.Config × Nat
  | 0, c => (c,0)
  | T+1, c =>
    match M.step c with
    | none => (c,0)
    | some d =>
      let r := run T d
      (r.1,r.2+1)

theorem run_le (T : Nat) (c : M.Config) : (M.run T c).2 ≤ T := by
  induction T generalizing c with
  | zero => exact Nat.le_refl _
  | succ T ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ (ih _)

variable {M} {t u T : Nat} {x y z : M.Config}

theorem Halts.run_eq (h : M.Halts x t z) (ht : t ≤ T) : M.run T x = (z,t) := by
  induction h generalizing T with
  | stop h => cases T <;> simp [run,h]
  | next h _ ih =>
    cases T with
    | zero => omega
    | succ T => rw [run,h]; simp only [ih (T := T) (by omega)]

theorem Halts.unique (h : M.Halts x t y) (g : M.Halts x u z) : y = z ∧ t = u := by
  have he := (h.run_eq (Nat.le_max_left t u)).symm.trans (g.run_eq (Nat.le_max_right t u))
  exact Prod.mk.inj he

end Machine
end HookLean.BitMachine
