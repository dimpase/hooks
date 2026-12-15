import HookMathlib.ArrayCandidates
import HookMathlib.ClassSize
import HookLean.StateBound

/-!
# Recovering the omitted entries from paired totals

The lines through a chosen corner meet away from their other points.
Each noncentral point is the last unknown entry of one paired plane.
This recovers all three lines except for the corner, after which one
more paired total suffices. The even margins and slacks are then forced.
-/

noncomputable section
namespace HookLean.Young.Arrays
open Paired Finset
open scoped Classical

variable {a b c : Axis} {n : ℕ}
local notation "Index" => Cell a.length b.length c.length

/-- Cancel all the known entries of the paired plane containing p. -/
private theorem force_entry {y z : Records a b c n} (p : Index)
    (r : Fin (a.length+b.length+c.length)) (hp : touches r false p = true)
    (ht : touches r true p ≠ true)
    (h : ∀ q, q ≠ p → ∀ s, touches r s q = true → entries y.val q = entries z.val q) :
    entries y.val p = entries z.val p := by
  have he : plane (entries y.val) r true = plane (entries z.val) r true := by
    apply sum_congr rfl
    intro q _
    split
    · next hq => exact h q (by rintro rfl; contradiction) _ hq
    · rfl
  have hb := (allowed_balanced y.property r).1.trans (allowed_balanced z.property r).1.symm
  rw [he] at hb
  have hf := Nat.add_right_cancel hb
  unfold plane at hf
  rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ (fun q =>
    if touches r false q then entries z.val q else 0) (mem_univ p), ite_eq_left hp, ite_eq_left hp] at hf
  have hu : (∑ q ∈ univ.erase p, if touches r false q then entries y.val q else 0) =
      ∑ q ∈ univ.erase p, if touches r false q then entries z.val q else 0 := by
    apply sum_congr rfl
    intro q hq
    split
    · next hq' => exact h q (mem_erase.mp hq).1 _ hq'
    · rfl
  rw [hu] at hf
  exact Nat.add_right_cancel hf

variable (i : Fin a.length) (j : Fin b.length) (k : Fin c.length)

/-- Equality off the three lines already determines the entire array. -/
theorem recover_lines {y z : Records a b c n}
    (h : ∀ p, ¬Omitted i j k p → entries y.val p = entries z.val p) : y = z := by
  let corner : Index := ((i,false),(j,false),(k,false))
  have away (p : Index) (ne : p ≠ corner) : entries y.val p = entries z.val p := by
    by_cases hp : Omitted i j k p
    · simp only [Omitted] at hp
      by_cases hi : p.1.1 = i
      · by_cases hj : p.2.1.1 = j
        · have hk : p.2.2.1 ≠ k := by
            unfold corner at ne
            grind
          refine force_entry p (posC _ _ p.2.2.1)
            ((touchesC ..).mpr (Prod.ext rfl hp.2.2.1)) ?_ ?_
          · simp [touchesC, Prod.ext_iff, hp.2.2.1]
          · intro q hq s hs
            apply h
            rw [touchesC, Prod.ext_iff] at hs
            unfold Omitted
            grind
        · refine force_entry p (posB _ _ p.2.1.1)
            ((touchesB ..).mpr (Prod.ext rfl hp.2.1)) ?_ ?_
          · simp [touchesB, Prod.ext_iff, hp.2.1]
          · intro q hq s hs
            apply h
            rw [touchesB, Prod.ext_iff] at hs
            unfold Omitted
            grind
      · refine force_entry p (posA _ _ p.1.1)
          ((touchesA ..).mpr (Prod.ext rfl hp.1)) ?_ ?_
        · simp [touchesA, Prod.ext_iff, hp.1]
        · intro q hq s hs
          apply h
          rw [touchesA, Prod.ext_iff] at hs
          unfold Omitted
          grind
    · exact h p hp
  apply record_ext
  funext p
  by_cases hp : p = corner
  · subst p
    exact force_entry corner (posA _ _ i) ((touchesA ..).mpr rfl)
      (by simp [touchesA, corner]) fun q hq _ _ => away q hq
  · exact away p hp

/-- Record each sign cell as a bit and each remaining free cell as a
number between 0 and n. The choice of margins is recoverable too. -/
def candidate (y : Records a b c n) : Candidate i j k n :=
  (fun p => ⟨entries y.val p.val, Nat.lt_succ_of_le
    (((allowed_iff _).mp y.property).2.2.2 p.val p.property)⟩,
   fun p => y.val.2.2.2 p.val)

theorem candidate_injective :
    Function.Injective (candidate (n := n) i j k) := by
  intro y z he
  apply recover_lines i j k
  intro p hp
  by_cases hs : SignCell p
  · exact congrArg (@Fin.val 2) (congrFun (congrArg Prod.fst he) ⟨p,hs⟩)
  · exact congrArg Fin.val (congrFun (congrArg Prod.snd he) ⟨p,hs,hp⟩)

set_option synthInstance.maxSize 256 in
theorem record_count (n : ℕ) (ha : 0 < a.length) (hb : 0 < b.length) (hc : 0 < c.length) :
    Nat.card (Records a b c n) ≤ 2^(4*a.length*b.length*c.length) *
      (n+1)^(4*a.length*b.length*c.length+2-(a.length+b.length+c.length)) := by
  rw [Nat.card_eq_fintype_card, ← candidate_card ⟨0,ha⟩ ⟨0,hb⟩ ⟨0,hc⟩]
  exact Fintype.card_le_of_injective _ (candidate_injective ⟨0,ha⟩ ⟨0,hb⟩ ⟨0,hc⟩)

/-- The direct enumeration bound, summing the number of admissible
records over the actual list of leg-permutation triples. -/
theorem enumeration_bound (a b c : Axis) (n : ℕ) (ha : 0 < a.length) (hb : 0 < b.length)
    (hc : 0 < c.length) :
    ((pairs (plans a) (pairs (plans b) (plans c))).map fun p =>
      Nat.card (Records p.1.2 p.2.1.2 p.2.2.2 n)).sum ≤
      a.length.factorial * b.length.factorial * c.length.factorial *
        2^(4*a.length*b.length*c.length) *
        (n+1)^(4*a.length*b.length*c.length+2-(a.length+b.length+c.length)) := by
  let bound := 2^(4*a.length*b.length*c.length) *
    (n+1)^(4*a.length*b.length*c.length+2-(a.length+b.length+c.length))
  refine (List.sum_le_length_nsmul _ bound ?_).trans ?_
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨u, hu, hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hp
    obtain ⟨w, hw, hv⟩ := List.mem_flatMap.mp hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    have h₁ := StateBound.plan_rank hu
    have h₂ := StateBound.plan_rank hw
    have h₃ := StateBound.plan_rank ht
    simpa only [bound, h₁, h₂, h₃] using
      record_count (a := u.2) (b := w.2) (c := t.2) n (h₁.symm ▸ ha) (h₂.symm ▸ hb) (h₃.symm ▸ hc)
  · rw [List.length_map, triple_count, Symmetric.fact_eq, Symmetric.fact_eq, Symmetric.fact_eq,
      smul_eq_mul, mul_assoc _ (2^_) _]

end HookLean.Young.Arrays
