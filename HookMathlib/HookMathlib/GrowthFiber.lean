import HookMathlib.ArrayBits
import HookMathlib.ArrayLabels
import HookMathlib.QuasiDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The affine fiber of a paired system

The binary enumeration retains all nonnegative integer solutions of the
affine equations. Each variable occurs in at least one equation, so it is
bounded by a right hand side. This also proves finiteness independently
of whether the particular axes come from partitions.
-/

noncomputable section
namespace HookLean.Growth
open Carry Paired Young Young.Arrays
open scoped Classical

section General
variable {I : Type} [Fintype I] {m : ℕ} (A : I → Column m) (u v : Vec m) (t : ℕ)

/-- Forget the finite bounds on the values in a binary assignment. -/
private def forgetBounds {j : ℕ} (x : Binary.Values A j) : I → ℕ := fun i => (x i).val

omit [Fintype I] in
private theorem forgetBounds_injective (j : ℕ) :
    Function.Injective (forgetBounds A (j := j)) := by
  intro x y h
  exact funext fun i => Fin.ext (congrFun h i)

private theorem value_le {x : I → ℕ} (hx : x ∈ fiber A u v t) {i : I} {r : Fin m}
    (h : (A i).coeff r = 1) : x i ≤ u r + t*v r := by
  rw [← hx.1 r]
  simpa only [h, Nat.mul_one] using Finset.single_le_sum
    (f := fun k => x k * (A k).coeff r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

private theorem fiber_image [DecidableEq I] (hA : ∀ i, ∃ r, (A i).coeff r = 1) {j : ℕ}
    (hb : ∀ r, u r + t*v r < 2^(j+1)) :
    fiber A u v t = ↑((Finset.univ.filter fun x : Binary.Values A (j+1) =>
      Binary.total A x = fun r => u r + t*v r).image (forgetBounds A)) := by
  ext x
  rw [Finset.mem_coe, Finset.mem_image]
  constructor
  · intro hx
    have hlt (i : I) : x i < 2 ^ Binary.width (j+1) (A i) := by
      cases hm : (A i).marked
      · obtain ⟨r, hr⟩ := hA i
        simpa only [Binary.width, hm, Bool.false_eq_true, ↓reduceIte] using
          lt_of_le_of_lt (value_le A u v t hx hr) (hb r)
      · have := hx.2 i hm
        simp [Binary.width, hm]
        omega
    exact ⟨fun i => ⟨x i, hlt i⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext hx.1⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun r => congrFun (Finset.mem_filter.mp hy).2 r, ?_⟩
    intro i hm
    have h := (y i).isLt
    simp [Binary.width, hm] at h
    unfold forgetBounds
    omega

theorem finite_fiber_of_unit (hA : ∀ i, ∃ r, (A i).coeff r = 1) :
    (fiber A u v t).Finite := by
  let N := ∑ r, (u r + t*v r)
  have hb : ∀ r, u r + t*v r < 2^(N+1) := by
    intro r
    have h : u r + t*v r ≤ N :=
      Finset.single_le_sum (f := fun i => u i + t*v i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ r)
    exact lt_trans (Nat.lt_succ_of_le h) Nat.lt_two_pow_self
  rw [fiber_image A u v t hA hb]
  exact Finset.finite_toSet _

private theorem wcount_eq [DecidableEq I] (hA : ∀ i, ∃ r, (A i).coeff r = 1) {j : ℕ}
    (hb : ∀ r, u r + t*v r < 2^(j+1)) :
    wcount (fiber A u v t) (weight A) =
      ∑ x : Binary.Values A (j+1),
        if Binary.total A x = (fun r => u r + t*v r) then Binary.weight A x else 0 := by
  have hf := finite_fiber_of_unit A u v t hA
  have he : hf.toFinset = (Finset.univ.filter fun x : Binary.Values A (j+1) =>
      Binary.total A x = fun r => u r + t*v r).image (forgetBounds A) := by
    ext x
    rw [Set.Finite.mem_toFinset, fiber_image A u v t hA hb, Finset.mem_coe]
  rw [wcount, dite_eq_left hf, he,
    Finset.sum_image (forgetBounds_injective A (j+1)).injOn, Finset.sum_filter]
  rfl

end General

theorem column_unit {d e f : ℕ} (i : Label d e f) : ∃ r, (column i).coeff r = 1 := by
  cases i with
  | inl p =>
    refine ⟨totalRow (posA e f p.1.1), ?_⟩
    simp [column, totalRow, posA, cell, hits]
  | inr j => exact ⟨capRow j, by simp [slack_cap]⟩

theorem finite_columns {d e f : ℕ} (u v : Vec (2*(d+e+f))) (t : ℕ) :
    (fiber (@column d e f) u v t).Finite :=
  finite_fiber_of_unit _ u v t column_unit

/-- The right side of an equation, written without a dependent row index. -/
def rowValue (a b c : Axis) (r : ℕ) : ℕ :=
  let x := (a ++ b ++ c).getD (r / 2) (0,0)
  if r % 2 = 0 then x.1 + x.2 + 1 else x.2

theorem contribution_fiber (a b c : Axis) {d e f n : ℕ}
    (hd : a.length = d) (he : b.length = e) (hf : c.length = f)
    (ha : size a = n) (hb : size b = n) (hc : size c = n)
    (u v : Vec (2*(d+e+f))) (t : ℕ)
    (h : ∀ r, rowValue a b c r.val = u r + t*v r) :
    contribution a b c n =
      phase a b c * wcount (fiber (@column d e f) u v t) (weight column) := by
  subst d e f
  have hl : n < 2^(n.log2+1) := by
    by_cases hn : n = 0
    · exact hn ▸ Nat.two_pow_pos _
    · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have hs (r) := lt_of_le_of_lt (rhs_le a b c n ha hb hc r) hl
  have hr : rhs a b c = fun r => u r + t*v r := funext h
  rw [contribution, exact_count _ _ _ hs, ← labels_map,
    Binary.histogram_eq _ (labels_nodup ..) mem_labels, hr,
    wcount_eq _ _ _ _ column_unit (j := n.log2) (fun r => by rw [← h]; exact hs r)]

end HookLean.Growth
