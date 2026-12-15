import HookMathlib.RestrictionDefs

/-!
# Coefficients and the geometric factors of the square

A graded set is used through the cardinalities of its degree fibers.
The operator `diff s` multiplies a sequence by `1 - t^s`, with zero
coefficients in negative degrees. A free natural variable of degree
`s` is removed by this operator. No convergence assumption is needed.
-/

noncomputable section
namespace HookLean.Young.Square

variable {α β γ : Type*}

/-- Integer sequence with one entry per nonnegative degree. -/
abbrev Seq := ℕ → ℤ

abbrev Fiber (f : α → ℕ) (j : ℕ) := {x // f x = j}

def count (f : α → ℕ) : Seq := fun j => Nat.card (Fiber f j)

def LocallyFinite (f : α → ℕ) : Prop := ∀ j, Finite (Fiber f j)

theorem LocallyFinite.pull {f : α → ℕ} {g : β → ℕ} (h : LocallyFinite f)
    (u : β → α) (hu : Function.Injective u) (he : ∀ x, f (u x) = g x) :
    LocallyFinite g := by
  intro j
  have := h j
  refine Finite.of_injective (fun x : Fiber g j =>
    (⟨u x.val, (he _).trans x.property⟩ : Fiber f j)) ?_
  exact fun _ _ e => Subtype.ext (hu (congrArg Subtype.val e))

theorem split_count {f : α → ℕ} (hf : LocallyFinite f) (e : β ⊕ γ ≃ α)
    (g : β → ℕ) (h : γ → ℕ) (hg : ∀ b, f (e (.inl b)) = g b)
    (hh : ∀ c, f (e (.inr c)) = h c) :
    count f = count g + count h := by
  funext j
  have := (hf.pull (fun b => e (.inl b))
    (fun _ _ h => Sum.inl.inj (e.injective h)) hg) j
  have := (hf.pull (fun c => e (.inr c))
    (fun _ _ h => Sum.inr.inj (e.injective h)) hh) j
  let u : Fiber (Sum.elim g h) j ≃ Fiber f j :=
    e.subtypeEquiv fun x => by cases x <;> simp [hg,hh]
  let v : Fiber (Sum.elim g h) j ≃ Fiber g j ⊕ Fiber h j := Equiv.subtypeSum
  simp only [count, Pi.add_apply, Nat.card_congr (u.symm.trans v), Nat.card_sum, Nat.cast_add]

def shift (s : ℕ) (F : Seq) : Seq := fun j => if s ≤ j then F (j-s) else 0

def diff (s : ℕ) (F : Seq) : Seq := F - shift s F

theorem count_shift (s : ℕ) (f : α → ℕ) :
    count (fun x => f x + s) = shift s (count f) := by
  funext j
  rw [shift]
  by_cases hj : s ≤ j
  · rw [ite_eq_left hj]
    exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeEquivRight fun x => by dsimp; omega))
  · have he : IsEmpty (Fiber (fun x => f x + s) j) :=
      ⟨fun x => by have := x.property; dsimp at this; omega⟩
    simp [count, hj]

theorem diff_add (s : ℕ) (F G : Seq) : diff s (F+G) = diff s F + diff s G := by
  funext j
  simp only [diff, shift, Pi.sub_apply, Pi.add_apply]
  split <;> ring

theorem diff_scale (s : ℕ) (F : Seq) :
    diff s (fun j => 6 * F j) = fun j => 6 * diff s F j := by
  funext j
  simp only [diff, shift, Pi.sub_apply]
  split <;> ring

theorem diff_injective {s : ℕ} (hs : 0 < s) : Function.Injective (diff s) := by
  intro F G h
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hj := congrFun h j
    simp only [diff, shift, Pi.sub_apply] at hj
    by_cases hsj : s ≤ j
    · simpa only [hsj, ↓reduceIte, ih (j-s) (by omega), sub_left_inj] using hj
    · simpa [hsj] using hj

/-- A free increment increasing degree by `s`. -/
def gap (s : ℕ) (f : α → ℕ) : ℕ × α → ℕ := fun x => s*x.1 + f x.2

theorem gap_finite {s : ℕ} {f : α → ℕ} (hf : LocallyFinite (gap s f)) : LocallyFinite f :=
  hf.pull (fun x => (0,x)) (fun _ _ h => congrArg Prod.snd h) (by simp [gap])

private def zeroSucc (α : Type*) : α ⊕ (ℕ × α) ≃ ℕ × α where
  toFun
    | .inl x => (0,x)
    | .inr (k,x) => (k+1,x)
  invFun
    | (0,x) => .inl x
    | (k+1,x) => .inr (k,x)
  left_inv := by rintro (x | ⟨k,x⟩) <;> rfl
  right_inv := by rintro ⟨(_|k),x⟩ <;> rfl

theorem diff_gap {s : ℕ} {f : α → ℕ} (hf : LocallyFinite (gap s f)) :
    diff s (count (gap s f)) = count f := by
  have h := split_count hf (zeroSucc α) f (fun x => gap s f x + s)
    (by simp [zeroSucc,gap]) (by rintro ⟨k,x⟩; simp [zeroSucc,gap]; ring)
  rw [count_shift] at h
  exact sub_eq_iff_eq_add.mpr h

/-- Clear four factors `1 - t²` and one factor `1 - t⁴`. -/
def clear (F : Seq) : Seq := diff 4 (diff 2 (diff 2 (diff 2 (diff 2 F))))

theorem clear_injective : Function.Injective clear :=
  (diff_injective (by decide : 0 < 4)).comp
    ((diff_injective (by decide : 0 < 2)).comp
      ((diff_injective (by decide : 0 < 2)).comp
        ((diff_injective (by decide : 0 < 2)).comp (diff_injective (by decide : 0 < 2)))))

theorem clear_scale (F : Seq) : clear (fun j => 6 * F j) = fun j => 6 * clear F j := by
  simp only [clear, diff_scale]

end HookLean.Young.Square
