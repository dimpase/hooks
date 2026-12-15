import HookLean.Extraction

/-!
# Evaluating the Jacobi–Trudi samples

This is a small executable illustration, independent of the character expansion.
At pᵢ = i xᵢ the generating series for h is exp(∑ xᵢ tⁱ).
We use integer entries Hᵣ = r! hᵣ and distribute the factor n! among the
rows during Laplace expansion. Both divisions in the code are exact on the
indices used, by `JT.ratio_exact` and `JT.choose_exact`.

Laplace expansion is intended for small examples. No general identification of
the determinant with a representation-theoretic character is assumed or proved
here. For size three we prove agreement with all three explicit character rows.
-/

namespace HookLean
namespace JT

/-- The integer coefficient r!/j! for the scaled Newton recurrence. -/
def ratio (r j : Nat) := fact r / fact j

theorem ratio_exact {r j : Nat} (h : j ≤ r) : ratio r j * fact j = fact r :=
  Nat.div_mul_cancel (fact_dvd_fact h)

/-- The list [H₀, …, Hᵣ] computed in increasing order.

Differentiating the generating series and taking the coefficient at tʳ gives
Hᵣ₊₁ = ∑_{j=0}^r (r!/j!) (r+1-j) x_{r+1-j} Hⱼ.
Lists use zero-based indices, so xᵢ is stored at i−1.
-/
def entries (x : Point) : Nat → List Nat
  | 0 => [1]
  | r+1 =>
    let prev := entries x r
    prev ++ [((List.range (r+1)).map fun j =>
      ratio r j * (r+1-j) * x.getD (r-j) 0 * prev.getD j 0).sum]

@[simp] theorem entries_length (x : Point) (r : Nat) :
    (entries x r).length = r+1 := by
  induction r <;> simp_all [entries]

/-- The r-th scaled complete symmetric function. -/
def H (x : Point) (r : Nat) := (entries x r).getD r 0

theorem lookup_H (x : Point) {j r : Nat} (h : j ≤ r) :
    (entries x r).getD j 0 = H x j := by
  induction r with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ r ih =>
    by_cases eq : j = r+1
    · subst j; rfl
    · rw [entries, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD]
      exact ih (by omega)

theorem H_zero (x : Point) : H x 0 = 1 := rfl

theorem H_succ (x : Point) (r : Nat) :
    H x (r+1) = ((List.range (r+1)).map fun j =>
      ratio r j * (r+1-j) * x.getD (r-j) 0 * H x j).sum := by
  rw [H, entries, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp), entries_length, Nat.sub_self]
  change List.sum (List.map _ _) = _
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [lookup_H x (Nat.le_of_lt_succ (List.mem_range.mp hj))]

/-- Choosing d units of the remaining degree s. -/
def choose (s d : Nat) := fact s / (fact d * fact (s-d))

theorem choose_exact {s d : Nat} (h : d ≤ s) :
    choose s d * (fact d * fact (s-d)) = fact s := by
  have hd := fact_mul_fact_dvd d (s-d)
  rw [Nat.add_sub_of_le h] at hd
  exact Nat.div_mul_cancel hd

/-- The product of the successive choices in one determinant term. -/
def allocations : Nat → List Nat → Nat
  | _, [] => 1
  | s, d :: ds => choose s d * allocations (s-d) ds

/-- A chosen sequence of degrees summing to n receives precisely
the multinomial factor n! / ∏ d!. -/
theorem allocations_exact {n : Nat} {ds : List Nat} (h : ds.sum = n) :
    allocations n ds * multiFact ds = fact n := by
  induction ds generalizing n with
  | nil => subst n; rfl
  | cons d ds ih =>
    rw [List.sum_cons] at h
    rw [allocations, multiFact, Nat.mul_assoc, Nat.mul_left_comm (allocations _ _),
      ih (show ds.sum = n-d by omega)]
    exact choose_exact (by omega)

/-- Expand the next row of the determinant. Here i is the original row index,
cols contains the original column indices that remain available, and k is
the position of a column within that list. Only k controls the sign.
The remaining degree s drops by d = λᵢ−i+j. -/
def laplace (hs : List Nat) : List Nat → Nat → List Nat → Nat → Int
  | [], _, _, s => if s = 0 then 1 else 0
  | l :: ls, i, cols, s =>
    (cols.zipIdx.map fun (j, k) =>
      let d := l + j - i
      if i ≤ l+j ∧ d ≤ s then
        let t := ((choose s d * hs.getD d 0 : Nat) : Int) *
          laplace hs ls (i+1) (cols.eraseIdx k) (s-d)
        if k % 2 = 0 then t else -t
      else 0).sum

end JT

/-- An independent Jacobi–Trudi evaluator for the scaled specialization n!s_λ. -/
def jtSample (lam x : List Nat) : Int :=
  JT.laplace (JT.entries x lam.sum) lam 0 (List.range lam.length) lam.sum

namespace JT

/-- Values on cycle types 1³, 2·1 and 3 of the standard S₃ representation. -/
def standard3 : Values
  | [3,0,0] => 2
  | [0,0,1] => -1
  | _ => 0

def trivial3 : Values := fun _ => 1

def sign3 : Values
  | [1,1,0] => -1
  | _ => 1

theorem grid_standard3 :
    ∀ x ∈ Grid.points 3, jtSample [2,1] x = scaled 3 standard3 x := by
  decide

theorem grid_trivial3 :
    ∀ x ∈ Grid.points 3, jtSample [3] x = scaled 3 trivial3 x := by
  decide

theorem grid_sign3 :
    ∀ x ∈ Grid.points 3, jtSample [1,1,1] x = scaled 3 sign3 x := by
  decide

end JT
end HookLean

