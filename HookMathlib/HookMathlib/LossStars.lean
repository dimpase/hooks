import HookMathlib.LossReindex

/-!
# Balanced stars and losses from invalid margins

At degree `2m+1` a margin `m+1` forces a loop and zero outside its
row and column. In the balanced matrix each pair on this star has
equal values. At degree `2m+2` take the same star without the loop
and increment the sum of its three values.
-/

namespace HookLean.Young.Loss

open Square (A B C D vertex vertex_cases matrix matrix_eq vertex_A vertex_B vertex_C vertex_D
  sum_vertices rowSum_eq colSum_eq)
variable {i : Fin 2} {s l m j : ℕ}

/-- The binary spoke has value zero in the left summand and one in the
right summand. For a first-line gap the second summand is empty. -/
abbrev Choices (i : Fin 2) (s : ℕ) := Fin (s+1) ⊕ Fin (if i = 0 then 0 else s)

private def free : Choices i s → ℕ
  | .inl b => b.val
  | .inr b => b.val

private def bond : Choices i s → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def other (t : Choices i s) : ℕ := s - (free t + bond t)

private theorem bond_le (t : Choices i s) : bond t ≤ 1 := by cases t <;> simp [bond]

private theorem bond_zero (t : Choices i s) (hi : i = 0) : bond t = 0 := by
  subst i
  rcases t with b | b
  · rfl
  · have := b.isLt
    simp at this

private theorem spoke_sum (t : Choices i s) : free t + bond t + other t = s := by
  rcases t with b | b
  · simp only [other, free, bond]
    omega
  · have := b.isLt
    simp only [other, free, bond]
    split at this <;> omega

private theorem choices_ext {t t' : Choices i s} (hb : free t = free t')
    (hc : bond t = bond t') : t = t' := by
  rcases t with b | b <;> rcases t' with b' | b' <;>
    simp only [free, bond, Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff] at * <;> omega

private theorem choices_exists (i : Fin 2) (b c d : ℕ) (hs : b + c + d = s)
    (hc : c ≤ 1) (hz : i = 0 → c = 0) :
    ∃ t : Choices i s, free t = b ∧ bond t = c ∧ other t = d := by
  have h : c = 0 ∨ c = 1 := by omega
  rcases h with rfl | rfl
  · exact ⟨.inl ⟨b,by omega⟩,rfl,rfl,by simp only [other,free,bond]; omega⟩
  · have hi : i ≠ 0 := by intro hi; exact Nat.one_ne_zero (hz hi)
    exact ⟨.inr ⟨b,by rw [ite_eq_right hi]; omega⟩,rfl,rfl,by simp only [other,free,bond]; omega⟩

private def star (l b c d : ℕ) : Square.Matrix :=
  matrix (vertex l b c d) (vertex b 0 0 0) (vertex c 0 0 0) (vertex d 0 0 0)

private theorem star_flow (hl : l ≤ 1) (hj : l + 2*s = j) (t : Choices i s) :
    IsFlow j 0 (star l (free t) (bond t) (other t)) := by
  constructor
  · have := spoke_sum t
    rw [sum_vertices]
    simp only [rowSum_eq, star, matrix, vertex_A, vertex_B, vertex_C, vertex_D]
    omega
  · intro p
    rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
      simp [rowSum_eq, colSum_eq, star, matrix]
  · intro p q h
    rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
      rcases vertex_cases q with rfl | rfl | rfl | rfl <;>
        first | contradiction | simp [star, matrix, hl, bond_le]

private def make (hl : l ≤ 1) (hj : l + 2*s = j) (hm : l + s = m+1) (t : Choices i s) :
    High m j i := by
  refine ⟨⟨_, star_flow hl hj t⟩, ?_, ?_⟩
  · have := spoke_sum t
    simp only [rowSum_eq, star, matrix, vertex_A, vertex_B, vertex_C, vertex_D]
    omega
  · intro hi
    simp [rowSum_eq, star, matrix, bond_zero t hi]

private theorem make_inj (hl : l ≤ 1) (hj : l + 2*s = j) (hm : l + s = m+1) :
    Function.Injective (make (i := i) hl hj hm) := by
  intro t t' h
  exact choices_ext (congrArg (fun F : High m j i => F.val.val (A,B)) h)
    (congrArg (fun F : High m j i => F.val.val (A,C)) h)

/-- At the odd degree the high margin saturates the union of its row
and column, leaving a symmetric star. -/
private theorem star_form (F : FullFlow 2 (2*m+1) 0) (hA : rowSum F.val A = m+1) :
    F.val = star 1 (F.val (A,B)) (F.val (A,C)) (F.val (A,D)) := by
  have ht := F.property.total
  rw [sum_vertices] at ht
  have ha := F.property.div A
  have hb := F.property.div B
  have hc := F.property.div C
  have hd := F.property.div D
  have hl := F.property.cap A A rfl
  simp only [rowSum_eq, colSum_eq, Pi.zero_apply] at ht hA ha hb hc hd
  conv_lhs => rw [← matrix_eq F.val]
  unfold star
  congr 2 <;> omega

private def makeOdd (m : ℕ) (i : Fin 2) : Choices i m → High m (2*m+1) i :=
  make (l := 1) (by decide) (by omega) (by omega)

private theorem makeOdd_surj (m : ℕ) (i : Fin 2) : Function.Surjective (makeOdd m i) := by
  rintro ⟨F,hA,hC⟩
  have hs := star_form F hA
  have hcap := F.property.cap A C rfl
  rw [hs] at hA hC
  simp only [rowSum_eq, star, matrix, vertex_A, vertex_B, vertex_C, vertex_D,
    Nat.add_zero] at hA hC
  obtain ⟨t,hb,hc,hd⟩ := choices_exists (s := m) i (F.val (A,B)) (F.val (A,C)) (F.val (A,D))
    (by omega) hcap hC
  refine ⟨t, Subtype.ext (Subtype.ext ?_)⟩
  change star 1 (free t) (bond t) (other t) = F.val
  rw [hb,hc,hd]
  exact hs.symm

/-- Exact odd loss from an invalid margin at the chosen line. -/
theorem bad_odd_card (m : ℕ) (p : Side 2) :
    Nat.card (Bad m (2*m+1) p) = if p.2 = 0 then m+1 else 2*m+1 := by
  have e := Equiv.ofBijective (makeOdd m p.2)
    ⟨make_inj (l := 1) (by decide) (by omega) (by omega), makeOdd_surj m p.2⟩
  rw [Nat.card_congr (badEquiv _ _ _), ← Nat.card_congr e, Nat.card_sum,
    Nat.card_fin, Nat.card_fin]
  split <;> omega

/-- Even loss from the same stars with the central loop removed. -/
theorem bad_even_card (m : ℕ) (p : Side 2) :
    (if p.2 = 0 then m+2 else 2*m+3) ≤ Nat.card (Bad m (2*m+2) p) := by
  rw [Nat.card_congr (badEquiv _ _ _)]
  refine le_trans ?_ (Nat.card_le_card_of_injective _
    (make_inj (l := 0) (s := m+1) (by decide) (by omega) (by omega)))
  rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]
  split <;> omega

/-- The four invalidity conditions are disjoint at degree `2m+1`. -/
theorem badAny_odd_card (m : ℕ) : Nat.card (BadAny m (2*m+1)) = 6*m+4 := by
  rw [← Nat.card_congr (badAnyEquiv m), Nat.card_sigma, sum_vertices]
  simp only [bad_odd_card, A, B, C, D]
  simp
  omega

end HookLean.Young.Loss
