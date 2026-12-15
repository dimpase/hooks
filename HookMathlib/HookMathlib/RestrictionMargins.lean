import HookMathlib.RestrictionDefs
import HookMathlib.Orbit
import HookMathlib.YoungFrobenius
import TauCeti.RepresentationTheory.CharacterTable.Pairing

/-!
# Two signed margins

Use natural entries for matrices. The active columns form a finite set,
allowing one to add a horizontal or vertical strip at a time. With all
columns active their number is the signed Young character pairing.
-/

noncomputable section
namespace HookLean.Young
open TauCeti Equiv ClassFunction Finset

variable {I J : Type} [Fintype I] [Fintype J] {n : ℕ}

structure IsTable (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ)
    (U : Finset J) (M : I × J → ℕ) : Prop where
  rows : ∀ i, rowSum M i = l i
  cols : ∀ k ∈ U, colSum M k = v k
  off : ∀ i k, k ∉ U → M (i,k) = 0
  cap : ∀ i k, s i ≠ t k → M (i,k) ≤ 1

abbrev Table (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ) (U : Finset J) :=
  {M : I × J → ℕ // IsTable s t l v U M}

variable {s : I → Bool} {t : J → Bool} {l : I → ℕ} {v : J → ℕ}
  {U : Finset J} {M : I × J → ℕ}

theorem IsTable.le_row (h : IsTable s t l v U M) (i : I) (k : J) : M (i,k) ≤ l i := by
  rw [← h.rows, rowSum]
  exact single_le_sum (f := fun k => M (i,k)) (fun _ _ => Nat.zero_le _) (mem_univ k)

theorem IsTable.le_total (h : IsTable s t l v U M) (p : I × J) :
    M p ≤ ∑ i, l i :=
  (h.le_row p.1 p.2).trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p.1))

instance (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ) (U : Finset J) :
    Finite (Table s t l v U) :=
  Finite.of_injective
    (fun M p => (⟨M.val p, Nat.lt_succ_of_le (M.property.le_total p)⟩ : Fin ((∑ i, l i)+1)))
    (fun _ _ h => Subtype.ext (funext fun p => congrArg Fin.val (congrFun h p)))

private theorem marked_false_iff (b c : Bool) :
    Paired.marked (b,c,false) = true ↔ b ≠ c := by
  cases b <;> cases c <;> decide

private def tableEquiv (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ)
    (hl : ∑ i, l i = n) :
    Table s t l v univ ≃ {x : I × J × Unit → Fin (n+1) //
      Admissible s t (fun _ => false) l v (fun _ => n) x} where
  toFun A :=
    ⟨fun p => ⟨A.val (p.1,p.2.1), Nat.lt_succ_of_le
      ((A.property.le_total _).trans_eq hl)⟩, by
      refine ⟨fun i => ?_, fun k => ?_, fun _ => ?_, fun p h => ?_⟩
      · simpa only [Fintype.sum_unique, rowSum] using A.property.rows i
      · simpa only [Fintype.sum_unique, colSum] using A.property.cols k (mem_univ _)
      · exact (sum_congr rfl (fun i _ => A.property.rows i)).trans hl
      · exact A.property.cap _ _ ((marked_false_iff _ _).mp h)⟩
  invFun A :=
    ⟨fun p => (A.val (p.1,p.2,())).val, by
      refine ⟨fun i => ?_, fun k _ => ?_, fun _ k h => (h (mem_univ k)).elim, fun i k h => ?_⟩
      · simpa only [Fintype.sum_unique, rowSum] using A.property.1 i
      · simpa only [Fintype.sum_unique, colSum] using A.property.2.1 k
      · exact A.property.2.2.2 (i,k,()) ((marked_false_iff _ _).mpr h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem table_card (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ)
    (hl : ∑ i, l i = n) :
    Nat.card (Table s t l v univ) =
      count n s t (fun _ : Unit => false) l v (fun _ => n) := by
  classical
  rw [Nat.card_congr (tableEquiv s t l v hl), count]
  refine @Nat.card_eq_fintype_card _ ?_

private theorem youngChar_trivial (g : Perm (Fin n)) :
    youngChar (fun _ : Unit => false) (fun _ => n) g = 1 := by
  have h : youngClass n (fun _ : Unit => false) (fun _ => n) =
      ofCharacter (Representation.trivial ℂ (Perm (Fin n)) ℂ) := by
    apply ch_injective
    rw [ch_young _ _ (by simp), Fintype.prod_unique, ch_apply,
      stableFrobeniusCharacteristic_trivial]
    rfl
  have he := congrArg (fun f : ClassFunction ℂ (Perm (Fin n)) => f.val g) h
  simpa only [youngClass_apply, ofCharacter_apply, Representation.char_trivial,
    Module.finrank_self, Nat.cast_one, Int.cast_eq_one] using he

/-- A pair of signed Young characters counts matrices with the capacity
one on precisely the cells where the two signs differ. -/
theorem young_pairing_table [DecidableEq I] [DecidableEq J]
    (s : I → Bool) (t : J → Bool) (l : I → ℕ) (v : J → ℕ) (hl : ∑ i, l i = n) :
    characterPairing (youngClass n s l) (youngClass n t v) = Nat.card (Table s t l v univ) := by
  rw [table_card s t l v hl, characterPairing_apply, Nat.card_perm, Nat.card_fin]
  have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  apply mul_left_cancel₀ hn
  rw [mul_inv_cancel_left₀ hn]
  have h := congrArg (Int.cast : ℤ → ℂ)
    (signed_orbit_count n s t (fun _ : Unit => false) l v (fun _ => n) hl)
  simp only [youngChar_trivial, mul_one, Int.cast_sum, Int.cast_mul, Int.cast_natCast] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun g _ => ?_
  rw [eq_of_isConj (youngClass n t v)
    (show IsConj g⁻¹ g from Perm.isConj_iff_cycleType_eq.mpr (Perm.cycleType_inv g))]
  rfl

end HookLean.Young
