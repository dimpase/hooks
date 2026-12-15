import HookMathlib.QuasiTranslation

/-!
# Eventual quasipolynomiality of signed affine counts

This is the one-parameter counting theorem needed in Section 5.2.
Induct on the set of coordinates allowed to vary. A translation between
two occupied fibers produces a difference of the counts given entirely by
proper boundary slices. Discrete integration finishes the induction.
-/

noncomputable section
namespace HookLean.Growth
open scoped Classical
open Slice

variable {I : Type} [Fintype I] {m : ℕ}

theorem slice_qp (A : I → Carry.Column m) (u v : Carry.Vec m)
    (hfin : ∀ t, (fiber A u v t).Finite) (s : Finset I) (b : I → ℕ) :
    EventuallyQP (count (fiber A u v) (weight A) s b) := by
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    by_cases h : ∀ T : ℕ, ∃ t > T, (part (fiber A u v) s b t).Nonempty
    · obtain ⟨d,hd,y,J⟩ := exists_jump A u v s b h
      apply EventuallyQP.of_difference hd
      have hface := boundary _ (weight A) hfin s ih b (b+y)
        (fun i => Nat.le_add_right _ _) (fun i hi => by rw [Pi.add_apply, J.fixed i hi, add_zero])
      apply (hface.shift d).congr
      intro t
      rw [Nat.add_comm d, J.count_eq u hfin b t]
    · push Not at h
      obtain ⟨T,hT⟩ := h
      apply (EventuallyQP.const 0).congr_tail (T+1)
      intro t ht
      exact (show count (fiber A u v) (weight A) s b t = 0 from by
        rw [count, hT t ht, wcount_empty]).symm

/-- Finite fibers of the nonnegative linear system with binary marked
columns have an eventually quasipolynomial signed count. -/
theorem fiber_qp (A : I → Carry.Column m) (u v : Carry.Vec m)
    (hfin : ∀ t, (fiber A u v t).Finite) :
    EventuallyQP (fun t => wcount (fiber A u v t) (weight A)) := by
  apply (slice_qp A u v hfin Finset.univ 0).congr
  intro t
  have he : part (fiber A u v) Finset.univ 0 t = fiber A u v t := by
    ext x
    simp [part]
  rw [count, he]

end HookLean.Growth
