import HookMathlib.ArrayEquiv

/-!
# Sign preservation in the array bijection

An entry affects as many even margins as it has true flags. Only the parity
of this number matters. The slacks contribute no sign. Restoring the phase
from the Frobenius legs gives the product of the three hook signs.
-/

noncomputable section
namespace HookLean.Young.Arrays
open Paired

variable {d e f j n : ℕ} {a b c : Axis}

/-- Sign of the array, before multiplication by the external phase. -/
def cellSign (X : Cell d e f → ℕ) : ℤ :=
  (-1 : ℤ) ^ ∑ p, (marked (p.1.2,p.2.1.2,p.2.2.2)).toNat * X p

theorem weight_eq (x : Raw d e f j) : Binary.weight column x = cellSign (entry x) := by
  rw [Binary.weight, Fintype.sum_sum_type]
  simp [cellSign, entry, column, cell, slack]

theorem sign_eq (X : Cell d e f → ℕ) :
    cellSign X = (-1 : ℤ) ^ ∑ p, evenCount (p.1.2,p.2.1.2,p.2.2.2) * X p := by
  rw [cellSign, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun p _ => (cell_parity _ _).symm

private theorem count_true {l : ℕ} (X : Cell d e f → ℕ)
    (B : Cell d e f → Fin l × Bool) (ρ : Fin l → Fin (d+e+f))
    (h : ∀ i p, touches (ρ i) true p = true ↔ B p = (i,true)) :
    (∑ p, (B p).2.toNat * X p) = ∑ i, plane X (ρ i) true := by
  unfold plane
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  simp only [h, Prod.ext_iff]
  cases hs : (B p).2 <;> simp

def chosen (a : Axis) (k : Choice a) : ℕ := ∑ i, (k i).val

theorem even_exponent (y : Records a b c n) :
    (∑ p, evenCount (p.1.2,p.2.1.2,p.2.2.2) * entries y.val p) =
      chosen a y.val.1 + chosen b y.val.2.1 + chosen c y.val.2.2.1 := by
  obtain ⟨ha,hb,hc,_⟩ := (allowed_iff _).mp y.property
  simp only [evenCount, add_mul, Finset.sum_add_distrib]
  rw [count_true (entries y.val) Prod.fst (posA _ _) (fun i p => touchesA i true p),
    count_true (entries y.val) (fun p => p.2.1) (posB _ _) (fun i p => touchesB i true p),
    count_true (entries y.val) (fun p => p.2.2) (posC _ _) (fun i p => touchesC i true p)]
  simp only [ha, hb, hc, margin, chosen, ↓reduceIte]

theorem hook_sign (a : Axis) (k : Choice a) :
    (-1 : ℤ) ^ (a.map Prod.snd).sum * (-1 : ℤ) ^ chosen a k = hookSign a k := by
  have hs : (a.map Prod.snd).sum =
      (∑ i, ((a.get i).2 - (k i).val)) + chosen a k := by
    rw [chosen, ← Finset.sum_add_distrib]
    calc
      (a.map Prod.snd).sum = ∑ i : Fin a.length, (a.get i).2 :=
        (Fin.sum_univ_fun_getElem a Prod.snd).symm
      _ = _ := Finset.sum_congr rfl fun i _ =>
        (Nat.sub_add_cancel (Nat.le_of_lt_succ (k i).isLt)).symm
  rw [hs, pow_add, mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one, hookSign]

def signs (y : Data a b c n) : ℤ :=
  hookSign a y.1 * hookSign b y.2.1 * hookSign c y.2.2.1

variable (ha : size a = n) (hb : size b = n) (hc : size c = n)
  (hbits : n < 2^(j+1))

theorem records_weight (y : Records a b c n) :
    phase a b c * Binary.weight column (recordsEquiv ha hb hc hbits y).val =
      signs y.val := by
  rw [weight_eq, encoded_entry, sign_eq, even_exponent]
  simp only [phase, List.map_append, List.sum_append, pow_add, signs, ← hook_sign]
  ac_rfl

/-- Lemma 3.2 at the level of individual assignments, including the phase. -/
theorem assignment_weight (y : Records a b c n) :
    phase a b c * Binary.weight column
      (Binary.pack column (j+1) (assignmentEquiv ha hb hc hbits y).val) = signs y.val := by
  change phase a b c * Binary.weight column
    (wordsEquiv a b c (j+1) ((wordsEquiv a b c (j+1)).symm
      (recordsEquiv ha hb hc hbits y))).val = _
  rw [Equiv.apply_symm_apply, records_weight]

end HookLean.Young.Arrays
