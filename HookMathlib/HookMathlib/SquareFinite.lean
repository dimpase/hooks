import HookMathlib.SquareTails

/-!
# The finite numerator calculation

The only remaining sets to enumerate are the seven bits at each of
five central values of the circulation. Express their coefficients by
a fixed number of binary sums so that ordinary kernel reduction checks
the finite calculation.
-/

namespace HookLean.Young.Square

private def two (f : Fin 2 → ℤ) : ℤ := f 0 + f 1

private def overBits (f : Bits → ℤ) : ℤ :=
  two fun a => two fun b => two fun c => two fun d =>
    two fun e => two fun f' => two fun g => f (((a,b),(c,d)),e,f',g)

private theorem overBits_eq (f : Bits → ℤ) : ∑ b, f b = overBits f := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, overBits, two]

private theorem count_eq_sum {α : Type*} [Fintype α] (f : α → ℕ) (j : ℕ) :
    count f j = ∑ x, if f x = j then 1 else 0 := by
  rw [count, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

private def sample (h q : ℤ) (j : ℕ) : ℤ :=
  overBits fun b => if basis h (q,b) = j then 1 else 0

private def inner (h : ℤ) : Seq := fun j => sample h (-1) j + sample h 0 j + sample h 1 j

private theorem centre_count (h : ℤ) : count (centre h) = inner h := by
  funext j
  rw [count_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [overBits_eq]
  rfl

private theorem ends_count (h : ℤ) (j : ℕ) :
    count (ends h) j = sample h (-2) j + sample h 2 j := by
  rw [count_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [overBits_eq]
  rfl

def finitePart (h : ℤ) : Seq := fun j =>
  inner h j - (if 4 ≤ j then inner h (j-4) else 0) + (sample h (-2) j + sample h 2 j)

theorem finitePart_eq {h : ℤ} (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    clear (count (grade h)) = finitePart h := by
  rw [numerator h0 h1, centre_count]
  funext j
  rw [Pi.add_apply, ends_count]
  rfl

end HookLean.Young.Square
