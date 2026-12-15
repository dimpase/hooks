import Mathlib.Data.Int.Basic

/-!
# An arithmetic cost model for coefficient computations

The counters record integer additions and subtractions of coefficients.
The peak records the absolute values of both operands and the result at
every such operation. This model does not charge for control flow, signs,
index arithmetic, table access or maintaining the counters.
-/

namespace HookLean.RowDP

/-- Result, number of arithmetic operations, and peak absolute value. -/
structure Work (α : Type*) where
  value : α
  count : ℕ
  peak : ℕ

namespace Work

variable {α β : Type*} {a : α} {b : β} {x : Work α} {f : α → Work β}
  {c c' B B' : ℕ}

def ret (a : α) : Work α := ⟨a,0,0⟩

def seq (x : Work α) (f : α → Work β) : Work β :=
  let y := f x.value
  ⟨y.value, x.count + y.count, max x.peak y.peak⟩

def map (x : Work α) (f : α → β) : Work β := ⟨f x.value,x.count,x.peak⟩

/-- One addition or subtraction, including the sizes of the inputs. -/
def arith (neg : Bool) (u v : ℤ) : Work ℤ :=
  let w := if neg then u - v else u + v
  ⟨w,1,max u.natAbs (max v.natAbs w.natAbs)⟩

/-- A specification allowing upper bounds on both counters. -/
structure Verified (x : Work α) (a : α) (c B : ℕ) : Prop where
  result : x.value = a
  cost : x.count ≤ c
  size : x.peak ≤ B

theorem Verified.relax (h : x.Verified a c B) (hc : c ≤ c') (hB : B ≤ B') :
    x.Verified a c' B' := ⟨h.result,Nat.le_trans h.cost hc,Nat.le_trans h.size hB⟩

theorem Verified.map (h : x.Verified a c B) (g : α → β) :
    (x.map g).Verified (g a) c B := ⟨congrArg g h.result,h.cost,h.size⟩

theorem Verified.seq (h : x.Verified a c B) (h' : (f a).Verified b c' B) :
    (x.seq f).Verified b (c+c') B := by
  unfold Work.seq
  rw [h.result]
  exact ⟨h'.result,Nat.add_le_add h.cost h'.cost,max_le h.size h'.size⟩

theorem ret_verified (a : α) (c B : ℕ) : (ret a).Verified a c B :=
  ⟨rfl,Nat.zero_le _,Nat.zero_le _⟩

theorem arith_verified (neg : Bool) (u v : ℤ) {w : ℤ}
    (hw : (if neg then u-v else u+v) = w)
    (hu : u.natAbs ≤ B) (hv : v.natAbs ≤ B) (hw' : w.natAbs ≤ B) :
    (arith neg u v).Verified w 1 B := by
  unfold arith
  rw [hw]
  exact ⟨rfl,le_rfl,max_le hu (max_le hv hw')⟩

end Work
end HookLean.RowDP
