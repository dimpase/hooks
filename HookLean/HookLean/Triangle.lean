import HookLean.Univariate

/-!
# Forward differences by a triangular table

The input is sampled once on x, …, x+k. Each new row is the list
of adjacent differences of the previous row. The executable function
also counts its scalar subtractions.
-/

namespace HookLean

/-- The initial k+1 entries of the difference table at x. -/
def samples (k : Nat) (f : Nat → Int) (x : Nat) : List Int :=
  (List.range (k+1)).map fun i => f (x+i)

@[simp] theorem samples_length (k : Nat) (f : Nat → Int) (x : Nat) :
    (samples k f x).length = k+1 := by simp [samples]

/-- Advance one row, subtracting the left entry from the right. -/
def adjacent (xs : List Int) := List.zipWith (· - ·) xs.tail xs

theorem adjacent_samples (k : Nat) (f : Nat → Int) (x : Nat) :
    adjacent (samples (k+1) f x) = samples k (fun t => f (t+1) - f t) x := by
  apply List.ext_getElem
  · simp [adjacent]
  · intro i _ _
    simp only [adjacent, samples, List.getElem_zipWith, List.getElem_tail, List.getElem_map,
      List.getElem_range, Nat.add_assoc]

/-- Each new entry is produced by one subtraction. The second component
counts exactly these entries over all rows following the input row. -/
def triangle : Nat → List Int → Int × Nat
  | 0, xs => (xs.headD 0, 0)
  | k+1, xs =>
    let ys := adjacent xs
    let result := triangle k ys
    (result.1, result.2 + ys.length)

private theorem diff_shift (k : Nat) (f : Nat → Int) (x : Nat) :
    diff k (fun t => f (t+1)) x = diff k f (x+1) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [diff, diff, ih, ih]

private theorem triangle_step (k : Nat) :
    k * (k+1) / 2 + (k+1) = (k+1) * (k+2) / 2 := by
  rw [show (k+1)*(k+2) = k*(k+1)+2*(k+1) by grind]
  omega

theorem triangle_correct (k : Nat) (f : Nat → Int) (x : Nat) :
    triangle k (samples k f x) = (diff k f x, k*(k+1)/2) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [triangle, adjacent_samples, ih]
    simp only [samples_length, triangle_step]
    rw [diff_sub, diff_shift, diff]

/-- A forward difference using the triangular table instead of recomputing
the two overlapping subproblems at each call. -/
def fastDiff (k : Nat) (f : Nat → Int) (x : Nat) : Int :=
  (triangle k (samples k f x)).1

theorem fastDiff_eq (k : Nat) (f : Nat → Int) (x : Nat) :
    fastDiff k f x = diff k f x := by
  rw [fastDiff, triangle_correct]

theorem triangle_subtractions (k : Nat) (f : Nat → Int) (x : Nat) :
    (triangle k (samples k f x)).2 = k*(k+1)/2 := by
  rw [triangle_correct]

end HookLean

