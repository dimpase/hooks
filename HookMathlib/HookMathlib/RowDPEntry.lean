import HookMathlib.RowDPBounds
import HookMathlib.RowDPRecurrence
import HookMathlib.RowDPCost

/-!
# A scalar update with at most two additions or subtractions

Each table retains column sums and exterior degree between zero and
`n`. The recurrence refers only to other keys in this box, so truncating
the state never alters a retained entry.
-/

namespace HookLean.RowDP

open Hooks Polynomial Work
variable {d e n B : ℕ}

abbrev Store (e n : ℕ) := Key e n → ℤ

/-- The finite part of the polynomial state. -/
noncomputable def project (n : ℕ) (U : State e) : Store e n :=
  fun k => (U (values k.1)).coeff k.2.val

def down (a : Fin (n+1)) : Fin (n+1) := ⟨a.val-1, by omega⟩

def lower (c : Bounded e n) (j : Fin (2*e)) : Bounded e n :=
  Function.update c j (down (c j))

theorem lower_values (c : Bounded e n) (j : Fin (2*e)) :
    values (lower c j) = values c - Pi.single j 1 := by
  funext k
  by_cases h : k = j <;> simp [values, lower, down, h]

theorem lower_le (c : Bounded e n) (j k : Fin (2*e)) : lower c j k ≤ c k := by
  by_cases h : k = j <;> simp [lower, down, h]
  exact Nat.sub_le _ _

theorem lower_ne (c : Bounded e n) (j : Fin (2*e)) (h : 0 < (c j).val) :
    c ≠ lower c j := by
  intro hc
  have hval := congrArg Fin.val (congrFun hc j)
  simp [lower, down] at hval
  omega

/-- The previous exterior degree. Missing negative degrees count as zero. -/
def shiftRead (U : Store e n) (c : Bounded e n) (a : Fin (n+1)) : ℤ :=
  if a.val = 0 then 0 else U (c,down a)

theorem shiftRead_project (U : State e) (c : Bounded e n) (a : Fin (n+1)) :
    shiftRead (project n U) c a = (X * U (values c)).coeff a.val := by
  simp only [shiftRead, project, down]
  cases a.val <;> simp

theorem project_bound {U : State e} (h : Small B U) (k : Key e n) :
    (project n U k).natAbs ≤ B := h _ _

theorem shiftRead_bound {U : State e} (h : Small B U) (c : Bounded e n) (a : Fin (n+1)) :
    (shiftRead (project n U) c a).natAbs ≤ B := by
  rw [shiftRead]
  split
  · simp
  · exact project_bound h _

def two (neg : Bool) (x y z : ℤ) : Work ℤ :=
  (arith neg x y).seq fun t => arith neg t z

private theorem two_verified (neg : Bool) (x y z w : ℤ)
    (hw : (if neg then x-y-z else x+y+z) = w)
    (hx : x.natAbs ≤ B) (hy : y.natAbs ≤ B) (hz : z.natAbs ≤ B) (hw' : w.natAbs ≤ B) :
    (two neg x y z).Verified w 2 (2*B) := by
  have hmid : (if neg then x-y else x+y).natAbs ≤ 2*B := by
    split
    · exact (Int.natAbs_sub_le _ _).trans (by omega)
    · exact (Int.natAbs_add_le _ _).trans (by omega)
  have hfirst := arith_verified neg x y rfl (by omega) (by omega) hmid
  unfold two
  refine hfirst.seq (f := fun t => arith neg t z)
    (arith_verified neg _ z (w := w) ?_ hmid (by omega) (by omega))
  cases neg <;> simpa using hw

/-- Read from the old table `U` and the already computed part of `V`. -/
def entryAt (p : Cell d e) (U V : Store e n) (k : Key e n) : Work ℤ :=
  let c := k.1
  let a := k.2
  if (c p.2).val = 0 then ret (U k) else
    let b := lower c p.2
    if opposite p then two true (U k) (U (b,a)) (shiftRead V b a)
    else two false (U k) (shiftRead U b a) (V (b,a))

/-- The sole constraint on the new table is that its predecessor column
vector has already been computed, when that vector exists. -/
theorem entryAt_verified (p : Cell d e) (U : State e) (V : Store e n) (k : Key e n)
    (hu : Small B U) (hv : Small B (transition n p U))
    (hprev : 0 < (k.1 p.2).val → ∀ a, V (lower k.1 p.2,a) =
      project n (transition n p U) (lower k.1 p.2,a)) :
    (entryAt p (project n U) V k).Verified (project n (transition n p U) k) 2 (2*B) := by
  by_cases h0 : (k.1 p.2).val = 0
  · have h : project n (transition n p U) k = project n U k :=
      congrArg (fun R : ℤ[X] => R.coeff k.2.val)
        (transition_zero n p U (values k.1) h0)
    simp only [entryAt, h0, ↓reduceIte, h]
    exact ret_verified _ _ _
  have hpos : 0 < (k.1 p.2).val := Nat.pos_of_ne_zero h0
  have hr := transition_recurrence p U (values k.1)
    (Nat.le_of_lt_succ (k.1 p.2).isLt) hpos
  have ht : shiftRead V (lower k.1 p.2) k.2 =
      shiftRead (project n (transition n p U)) (lower k.1 p.2) k.2 := by
    simp only [shiftRead, hprev hpos]
  simp only [entryAt, h0, ↓reduceIte, ht, hprev hpos]
  split
  · next hp =>
    refine two_verified _ _ _ _ _ ?_ (project_bound hu k) (project_bound hu _)
      (shiftRead_bound hv _ _) (project_bound hv k)
    rw [shiftRead_project, lower_values]
    simp only [project, lower_values, ↓reduceIte]
    rw [ite_eq_left hp] at hr
    rw [hr, coeff_sub, coeff_sub]
  · next hp =>
    refine two_verified _ _ _ _ _ ?_ (project_bound hu k) (shiftRead_bound hu _ _)
      (project_bound hv _) (project_bound hv k)
    rw [shiftRead_project, lower_values]
    simp only [project, lower_values, Bool.false_eq_true, ↓reduceIte]
    rw [ite_eq_right hp] at hr
    rw [hr, coeff_add, coeff_add]

end HookLean.RowDP
