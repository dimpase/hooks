import HookMathlib.QuasiBoundary
import Mathlib.Order.WellQuasiOrder

/-!
# A nonnegative translation of the solution sets

Dickson's lemma on the unbounded sequence of occupied fibers gives two
comparable solutions. Keeping a second coordinate for the unused capacity
of every binary variable makes all the marked entries agree. The
difference of the two solutions is consequently a homogeneous solution
which preserves all weights and fixed coordinates.
-/

noncomputable section
namespace HookLean.Growth.Slice
open scoped Classical

variable {I : Type} [Fintype I] {m : ℕ}
variable (A : I → Carry.Column m) (u v : Carry.Vec m) (s : Finset I)

/-- A homogeneous solution with zero increments at binary and fixed coordinates. -/
structure Jump (d : ℕ) (y : I → ℕ) : Prop where
  total : ∀ r, ∑ i, y i * (A i).coeff r = d * v r
  binary : ∀ i, (A i).marked = true → y i = 0
  fixed : ∀ i ∉ s, y i = 0

theorem exists_jump (b : I → ℕ)
    (h : ∀ T : ℕ, ∃ t > T, (part (fiber A u v) s b t).Nonempty) :
    ∃ d : ℕ, 0 < d ∧ ∃ y, Jump A v s d y := by
  obtain ⟨φ,hφ,hx⟩ := Nat.exists_strictMono_subsequence h
  choose x hx using hx
  let unused (n : ℕ) (i : I) := if (A i).marked then 1 - x n i else 0
  obtain ⟨a,b',hab,hpair⟩ := wellQuasiOrdered_le (fun n => (x n, unused n))
  have hxle : x a ≤ x b' := hpair.1
  have hule : unused a ≤ unused b' := hpair.2
  let y : I → ℕ := x b' - x a
  have he : x b' = x a + y := funext fun i => (Nat.add_sub_of_le (hxle i)).symm
  have ht := hφ hab
  refine ⟨φ b' - φ a, Nat.sub_pos_of_lt ht, y, ?_, ?_, ?_⟩
  · intro r
    have h₀ := (hx a).1.1 r
    have h₁ := (hx b').1.1 r
    rw [he] at h₁
    simp only [Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib, h₀] at h₁
    rw [Nat.sub_mul]
    omega
  · intro i hi
    have hl : x a i ≤ x b' i := hxle i
    have hu : unused a i ≤ unused b' i := hule i
    simp only [unused, hi, ↓reduceIte] at hu
    have hb := (hx b').1.2 i hi
    change x b' i - x a i = 0
    omega
  · intro i hi
    change x b' i - x a i = 0
    rw [(hx a).2.2 i hi, (hx b').2.2 i hi, Nat.sub_self]

variable {A v s} {d : ℕ} {y : I → ℕ}

theorem Jump.weight_eq (J : Jump A v s d y) (x : I → ℕ) :
    weight A (x+y) = weight A x := by
  unfold weight
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : (A i).marked with
  | false => simp
  | true => rw [Pi.add_apply, J.binary i h, add_zero]

theorem Jump.fiber_iff (J : Jump A v s d y) (t : ℕ) (x : I → ℕ) :
    x+y ∈ fiber A u v (t+d) ↔ x ∈ fiber A u v t := by
  change ((∀ r, ∑ i, (x+y) i * (A i).coeff r = u r + (t+d)*v r) ∧ _) ↔ _
  simp only [fiber, Set.mem_ofPred_eq, Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib,
    J.total, ← Nat.add_assoc, Nat.add_right_cancel_iff]
  exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun hi => by
    rw [J.binary i hi, add_zero])

theorem Jump.part_iff (J : Jump A v s d y) (b : I → ℕ) (t : ℕ) (x : I → ℕ) :
    x+y ∈ part (fiber A u v) s (b+y) (t+d) ↔ x ∈ part (fiber A u v) s b t := by
  simp only [part, Set.mem_ofPred_eq, J.fiber_iff, Pi.le_def, Nat.add_le_add_iff_right, Pi.add_apply,
    Nat.add_right_cancel_iff]

theorem Jump.count_eq (J : Jump A v s d y) (hfin : ∀ t, (fiber A u v t).Finite)
    (b : I → ℕ) (t : ℕ) :
    count (fiber A u v) (weight A) s (b+y) (t+d) =
      count (fiber A u v) (weight A) s b t := by
  have h₀ := finite _ hfin s b t
  have h₁ := finite _ hfin s (b+y) (t+d)
  unfold count wcount
  rw [dite_eq_left h₀, dite_eq_left h₁]
  symm
  refine Finset.sum_bij (fun x _ => x+y) ?_ (fun _ _ _ _ h => add_right_cancel h) ?_
    (fun x _ => (J.weight_eq x).symm)
  · intro x hx
    exact h₁.mem_toFinset.mpr ((J.part_iff u b t x).mpr (h₀.mem_toFinset.mp hx))
  · intro z hz
    have hx := h₁.mem_toFinset.mp hz
    have hzy : z-y+y = z := by
      funext i
      exact Nat.sub_add_cancel ((Nat.le_add_left (y i) (b i)).trans (hx.2.1 i))
    refine ⟨z-y,h₀.mem_toFinset.mpr ((J.part_iff u b t _).mp ?_),hzy⟩
    rwa [hzy]

end HookLean.Growth.Slice
