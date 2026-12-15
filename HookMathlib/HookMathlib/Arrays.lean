import HookMathlib.ArraySigns
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The signed arrays are exactly the carry computation

This is the passage from Proposition 3.1 to Lemma 3.2 and the binary
algorithm. The three axes already incorporate the leg permutations, so
only the hook signs occur here. Determinant signs are applied outside.
-/

noncomputable section
namespace HookLean.Young
open Paired Carry
open scoped Classical

namespace Arrays

private theorem sum_ite_subtype {I : Type} [Fintype I] (P : I → Prop)
    [DecidablePred P] [Fintype (Subtype P)] (f : I → ℤ) :
    (∑ x, if P x then f x else 0) = ∑ y : Subtype P, f y.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

private theorem sum_ite_count {I : Type} [Fintype I] (P : I → Prop)
    [DecidablePred P] (z : ℤ) :
    (∑ x, if P x then z else 0) = z * (Nat.card (Subtype P) : ℤ) := by
  rw [sum_ite_subtype P (fun _ => z)]
  simp [mul_comm, Nat.card_eq_fintype_card]

/-- The count of admissible arrays is independent of the decision procedure. -/
theorem count_eq_card {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (n : ℕ) (s : I → Bool) (t : J → Bool) (u : K → Bool)
    (r : I → ℕ) (v : J → ℕ) (w : K → ℕ) :
    count n s t u r v w = Nat.card (Subtype (Admissible (n := n) s t u r v w)) :=
  Nat.card_eq_fintype_card.symm

/-- A hit in the exhaustive enumeration is counted once with its sign. -/
theorem histogram_solutions (a b c : Axis) (j : ℕ) :
    histogram (assignments (system a.length b.length c.length) j) (rhs a b c) =
      ∑ x : Solutions a b c j, Binary.weight column x.val := by
  rw [← labels_map, Binary.histogram_eq _ (labels_nodup ..) mem_labels]
  exact @sum_ite_subtype (Values a b c j) _
    (fun x => Binary.total column x = rhs a b c) _
    (inferInstance : Fintype (Solutions a b c j)) (fun x => Binary.weight column x)

/-- Count the fibre over each triple of choices of even margins. -/
theorem sum_records (a b c : Axis) (n : ℕ) :
    (∑ y : Records a b c n, signs y.val) =
      ∑ i : Choice a, ∑ k : Choice b, ∑ l : Choice c,
        hookSign a i * hookSign b k * hookSign c l *
          (count n Prod.snd Prod.snd Prod.snd (margin a i) (margin b k) (margin c l) : ℤ) := by
  rw [← sum_ite_subtype (Allowed a b c) (fun y : Data a b c n => signs y)]
  simp only [Fintype.sum_prod_type, Allowed, signs]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  rw [count_eq_card]
  exact sum_ite_count _ _

end Arrays

open Arrays

/-- For fixed leg permutations, the carry algorithm agrees with the signed
array sum over all choices of even margins. -/
theorem contribution_eq (a b c : Axis) (n : ℕ) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    contribution a b c n =
      ∑ i : Choice a, ∑ j : Choice b, ∑ k : Choice c,
        hookSign a i * hookSign b j * hookSign c k *
          (count n Prod.snd Prod.snd Prod.snd (margin a i) (margin b j) (margin c k) : ℤ) := by
  have hbits : n < 2^(n.log2+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  rw [contribution_correct a b c n hn ha hb hc, histogram_solutions, Finset.mul_sum,
    ← sum_records]
  exact (Fintype.sum_equiv (recordsEquiv ha hb hc hbits) _ _
    (fun y => (records_weight ha hb hc hbits y).symm)).symm

end HookLean.Young
