import HookMathlib.SquareEquiv

/-!
# Summing the two infinite tails

For both values of `h` all four breakpoints of the absolute values
lie in the fixed interval `[-2,2]`. Use the central points `-1,0,1`
and start the two geometric tails at `-2` and `2`. Each subsequent
step away from the origin increases the degree by four.
-/

namespace HookLean.Young.Square

abbrev Centre := Fin 3 × Bits
abbrev Ends := Bool × Bits

def centre (h : ℤ) : Centre → ℕ := fun x => basis h ((x.1.val : ℤ)-1,x.2)
def ends (h : ℤ) : Ends → ℕ := fun x => basis h (if x.1 then -2 else 2,x.2)

private def emit : Centre ⊕ (ℕ × Ends) → ℤ × Bits
  | .inl (i,b) => ((i.val : ℤ)-1,b)
  | .inr (k,d,b) => (if d then -2-(k : ℤ) else 2+(k : ℤ),b)

private def classify (x : ℤ × Bits) : Centre ⊕ (ℕ × Ends) :=
  if hl : x.1 ≤ -2 then .inr ((-2-x.1).toNat,true,x.2)
  else if hr : 2 ≤ x.1 then .inr ((x.1-2).toNat,false,x.2)
  else .inl (⟨(x.1+1).toNat, by omega⟩,x.2)

private def tails : Centre ⊕ (ℕ × Ends) ≃ ℤ × Bits where
  toFun := emit
  invFun := classify
  left_inv := by
    rintro (⟨i,b⟩ | ⟨k,d,b⟩)
    · have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl <;> rfl
    · cases d <;> simp [emit, classify]
      omega
  right_inv := by
    rintro ⟨q,b⟩
    simp only [classify]
    split
    · simp [emit]; omega
    · split <;> simp [emit] <;> omega

theorem u_le (b : Bits) : -1 ≤ u b ∧ u b ≤ 1 := by unfold u; omega
theorem v_le (b : Bits) : -1 ≤ v b ∧ v b ≤ 1 := by unfold v; omega
theorem ones_le (b : Bits) : ones b ≤ 7 := by unfold ones; omega

variable {h : ℤ}

/-- Beyond the endpoints there is one more free increment, of size four. -/
private theorem tails_degree (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : ℕ × Ends) :
    basis h (tails (.inr x)) = gap 4 (ends h) x := by
  change basis h (emit (.inr x)) = _
  rcases x with ⟨k,d,b⟩
  obtain ⟨hu,hu'⟩ := u_le b
  obtain ⟨hv,hv'⟩ := v_le b
  cases d <;>
    simp only [basis, emit, gap, ends, top, right, bottom, Bool.false_eq_true,
      ↓reduceIte] <;> omega

theorem numerator (h0 : 0 ≤ h) (h1 : h ≤ 1) :
    clear (count (grade h)) = diff 4 (count (centre h)) + count (ends h) := by
  have he := split_count (finite_basis h) tails (centre h) (gap 4 (ends h))
    (fun _ => rfl) (tails_degree h0 h1)
  have hf := (finite_basis h).pull (fun x => tails (.inr x))
    (fun _ _ h => Sum.inr.inj (tails.injective h)) (tails_degree h0 h1)
  rw [clear_grade, he, diff_add, diff_gap hf]

private theorem basis_le (h0 : 0 ≤ h) (h1 : h ≤ 1) (q : ℤ) (b : Bits) :
    basis h (q,b) ≤ 4*q.natAbs+12 := by
  obtain ⟨hu,hu'⟩ := u_le b
  obtain ⟨hv,hv'⟩ := v_le b
  have ho := ones_le b
  have ht : (top h q b).natAbs ≤ q.natAbs+2 := by unfold top; omega
  have hr : (right q b).natAbs ≤ q.natAbs+2 := by unfold right; omega
  have hb : (bottom q b).natAbs ≤ q.natAbs+1 := by unfold bottom; omega
  simp only [basis]
  omega

private theorem centre_le (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : Centre) : centre h x ≤ 16 :=
  (basis_le h0 h1 _ _).trans (by omega)

private theorem ends_le (h0 : 0 ≤ h) (h1 : h ≤ 1) (x : Ends) : ends h x ≤ 20 := by
  apply (basis_le h0 h1 _ _).trans
  split <;> decide

private theorem count_zero {α : Type*} {f : α → ℕ} {n j : ℕ} (hf : ∀ x, f x ≤ n) (hj : n < j) :
    count f j = 0 := by
  have : IsEmpty (Fiber f j) := ⟨fun x => (hj.not_ge (x.property ▸ hf x.val))⟩
  simp [count]

theorem numerator_zero (h0 : 0 ≤ h) (h1 : h ≤ 1) (j : ℕ) (hj : 20 < j) :
    clear (count (grade h)) j = 0 := by
  rw [numerator h0 h1]
  simp only [diff, shift, Pi.sub_apply, Pi.add_apply, ite_eq_left (show 4 ≤ j by omega)]
  rw [count_zero (centre_le h0 h1) (by omega), count_zero (centre_le h0 h1) (by omega),
    count_zero (ends_le h0 h1) hj]
  simp

end HookLean.Young.Square
