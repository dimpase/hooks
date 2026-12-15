import HookMathlib.FlowFill

/-!
# Lower bound for the central flow coefficient

The two crossing totals are both `j/2`, rounded down. A single loop
at the second root records the parity of `j`. The loop at the first
root is absent, exactly as required after division by `1+t`.
-/

noncomputable section
namespace HookLean.Young.Flow

variable {r T j : ℕ}

namespace Parameters
variable (z : Parameters r T)

def loop (j : ℕ) (p : Side (r+1)) : ℕ :=
  if p = (true, 0) then j%2 else 0

def fill (j : ℕ) : Data (r+1) := fun ⟨p,q⟩ =>
  if p.1 = q.1 then if p = q then loop j p else 0
  else cross z (j/2) p.1 p.2 q.2

theorem fill_row (j : ℕ) (b : Bool) (i : Fin (r+1)) :
    rowSum (fill z j) (b,i) = loop j (b,i) + row z (j/2) b i := by
  rw [rowSum, sum_side _ b]
  cases b <;> simp [fill,row]

theorem fill_col (j : ℕ) (b : Bool) (i : Fin (r+1)) :
    colSum (fill z j) (b,i) = loop j (b,i) + col z (j/2) (!b) i := by
  rw [colSum, sum_side _ b]
  cases b <;> simp [fill,col]

def flow (j : ℕ) (h : 4*(r+1)^2*T ≤ j/2) : Flow (r+1) j 0 := by
  refine ⟨fill z j,⟨?_,?_,?_⟩,?_⟩
  · rw [sum_side _ false]
    simp only [fill_row, Bool.not_false, Finset.sum_add_distrib, row_total z h]
    simp [loop]
    omega
  · rintro ⟨b,i⟩
    rw [fill_row, fill_col, balance z h b i, sub_self]
    rfl
  · intro p q hpq
    simp only [fill, hpq, ↓reduceIte, loop]
    split_ifs <;> omega
  · intro p hp _
    have he : p ≠ (true,0) := by intro h; subst p; contradiction
    simp [fill,loop,he]

theorem flow_injective (hj : 4*(r+1)^2*T ≤ j/2) :
    Function.Injective (fun z : Parameters r T => flow z j hj) := by
  intro z z' h
  funext p
  obtain ⟨⟨b,i⟩,k⟩ := p
  have hv := congrArg (fun F : Flow (r+1) j 0 => F.val ((b,i),(!b,k.succ))) h
  apply Fin.ext
  cases b <;> simpa only [flow, fill, Bool.not_false, Bool.not_true, Bool.false_eq_true,
    Bool.true_eq_false, ↓reduceIte, cross, Fin.cases_succ, given, add_right_inj] using hv

end Parameters

/-- The free coordinates range independently over intervals of size
linear in the degree. No asymptotic threshold is needed. -/
theorem card_lower {s : ℕ} (hs : 0 < s) (j : ℕ) :
    (j / (8*s^2) + 1)^(2*s*(s-1)) ≤ Nat.card (Flow s j 0) := by
  obtain _ | r := s
  · omega
  let T := j / (8*(r+1)^2)
  have h : 4*(r+1)^2*T ≤ j/2 := by
    have hj : 8*(r+1)^2*T ≤ j := Nat.mul_div_le j _
    rw [Nat.mul_assoc] at hj ⊢
    omega
  have hc := Nat.card_le_card_of_injective _ (Parameters.flow_injective h)
  simpa [Parameters, Side, T, Nat.card_eq_fintype_card] using hc

end HookLean.Young.Flow
