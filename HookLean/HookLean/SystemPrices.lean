import HookLean.SystemIndex

/-!
# From primitive charges to the table budget

`W` bounds the width of an address, `s` is a signed count width and
`I` bounds the binary index of a target digit. The common allowance
below dominates each operation of an individual table slot.
-/

namespace HookLean.BitModel.Index
open Dense Carry TreeWork

/-- A positive radix and enough address bits for the radix and the box. -/
structure Space (W D m : Nat) : Prop where
  pos : 0 < D
  digit : D < 2^W
  box : D^m ≤ 2^W

variable {W D m k s I U : Nat}

theorem Space.mono {d : Nat} (h : Space W D m) (hd : 0 < d) (hle : d ≤ D) : Space W d m :=
  ⟨hd, Nat.lt_of_le_of_lt hle h.digit, Nat.le_trans (Nat.pow_le_pow_left hle m) h.box⟩

theorem temp_space (hk : 0 < k) (hm : m ≤ 6*k) :
    Space (addressBits k) (2*(8*k^2)) m := by
  let D := 2*(8*k^2)
  have hp := StateBound.width_pos hk
  have hd : 1 < D := by unfold D; omega
  have he : 2*(k+k+k) = 6*k := by omega
  have hb (i : Nat) (hi : i < D^(6*k)) : i < 2^(addressBits k) := by
    have h := temporary_address hk (Nat.le_refl k) (Nat.le_refl k) (Nat.le_refl k)
      (i := i) (by rw [he]; exact hi)
    by_cases h0 : i = 0
    · rw [h0]; exact Nat.two_pow_pos _
    exact (Nat.log2_lt h0).mp h
  refine ⟨by omega, hb D ?_, ?_⟩
  · have h := Nat.pow_lt_pow_right hd (show 1 < 6*k by omega)
    rwa [Nat.pow_one] at h
  · exact Nat.le_of_not_gt (fun h => Nat.lt_irrefl _ (hb _
      (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega : 0 < D) hm))))

theorem carry_space (hk : 0 < k) (hm : m ≤ 6*k) :
    Space (addressBits k) (8*k^2) m :=
  (temp_space hk hm).mono (StateBound.width_pos hk) (by omega)

/-- A budget shared by the individual fields of `Dense.Prices`. -/
def piece (W s m I : Nat) : Nat :=
  32*((m+1)*(W+1)^2) + 8*((m+1)*I) + 16*s

def units (W s m I : Nat) := 16 * piece W s m I

theorem piece_le (h : units W s m I ≤ U) : piece W s m I ≤ U :=
  Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 16)) h

theorem piece_mono {J : Nat} (h : I ≤ J) : piece W s m I ≤ piece W s m J :=
  Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)) _) _

def transfer (W s : Nat) := 2*W + 2*s + 4

def selectCost (W I m : Nat) := m*(4*W+2*I+6)+1

theorem units_le {t : Nat} (ht : 0 < t) (hw : W ≤ addressBits k) (hm : m ≤ 6*k)
    (hi : I ≤ t) (hs : s ≤ (OutputBound.rate k + 2)*t) : units W s m I ≤ base k * t := by
  have hdim : m+1 ≤ (6*k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_trans (Nat.add_le_add_right hm 1) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₁ : (m+1)*(W+1)^2 ≤ (6*k+1)^2*(addressBits k+1)^2 * t :=
    Nat.le_trans (Nat.mul_le_mul hdim (Nat.pow_le_pow_left (Nat.add_le_add_right hw 1) 2))
      (Nat.le_mul_of_pos_right _ ht)
  have h₂ : (m+1)*I ≤ (6*k+1)*(OutputBound.rate k+2)*t :=
    Nat.mul_le_mul (Nat.le_trans (Nat.add_le_add_right hm 1)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hi
  have h₃ : s ≤ (6*k+1)*(OutputBound.rate k+2)*t :=
    Nat.le_trans hs (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  rw [units, base, Nat.mul_assoc 16]
  apply Nat.mul_le_mul_left
  rw [piece, localBase, Nat.mul_assoc 32 _ t, Nat.add_mul _ _ t]
  omega

theorem units_word (k n : Nat) (hm : m ≤ 6*k) :
    units (addressBits k) (OutputBound.width k n) m (bits n) ≤ word k n :=
  units_le (Nat.succ_pos _) (Nat.le_refl _) hm (Nat.le_refl _) (Nat.le_refl _)

theorem units_leaf (k n : Nat) (hm : m ≤ 6*k) :
    units (addressBits k) (OutputBound.rate k+2) m (bits (bits n)) ≤ leafWord k n :=
  Nat.le_trans (units_le (Nat.succ_pos _) (Nat.le_refl _) hm (Nat.le_refl _)
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) (Nat.mul_le_mul_right _ (base_le_leafBase k))

variable (h : piece W s m I ≤ U)

include h in
theorem transfer_le : transfer W s ≤ U := by
  unfold transfer piece at *
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h
  omega

include h in
theorem add_le : 10*s ≤ U := by unfold piece at h; omega

include h in
theorem sub_le : 12*s ≤ U := by unfold piece at h; omega

include h in
theorem state_le (i : Fin (D^m)) : (state W D i).2 ≤ U := by
  simp only [state, digits_cost]
  unfold piece at h
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  rw [Nat.mul_left_comm W 18, Nat.mul_left_comm m 18, ← Nat.mul_assoc m W 8, Nat.mul_left_comm m 4]
  omega

include h in
theorem lookup_le (D : Nat) (w : Vec m) :
    (inside W D w).2 + (index W D w).2 + transfer W s ≤ U := by
  rw [inside_cost, index_cost]
  unfold transfer piece at *
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  rw [Nat.mul_left_comm W 12, Nat.mul_left_comm m 12 (W * W), ← Nat.mul_assoc m W 6,
    Nat.mul_left_comm m 4, Nat.mul_left_comm m 10, Nat.mul_left_comm m 12]
  omega

include h in
theorem guard_le (x y : Vec m) :
    (shift W x y).2 + (shift W y x).2 + 2 ≤ U := by
  rw [shift_cost, shift_cost]
  unfold piece at h
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  rw [Nat.mul_left_comm m 12, Nat.mul_left_comm m 4]
  omega

include h in
theorem select_le : selectCost W I m ≤ U := by
  unfold selectCost piece at *
  simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one] at h ⊢
  rw [Nat.mul_left_comm m 4, Nat.mul_left_comm m 2]
  omega

/-- Enough digit-address bits for the direct scan, including the end marker. -/
theorem direct_digit_width {n j : Nat} (hj : j ≤ bits n) : j < 2^(bits n) :=
  Nat.lt_of_le_of_lt hj Nat.lt_two_pow_self

/-- The matrix scan needs only the width of a digit index. -/
theorem leaf_digit_width {n j : Nat} (hj : j ≤ bits n) : j < 2^(bits (bits n)) := by
  apply Nat.lt_of_le_of_lt hj
  exact (Nat.log2_lt (Nat.ne_of_gt (Nat.succ_pos n.log2))).mp (Nat.lt_succ_self _)

theorem coordinate_width (hm : m ≤ 6*k) : m < 2^(addressBits k) := by
  have h : m ≤ addressBits k := by unfold addressBits; omega
  exact Nat.lt_of_le_of_lt h Nat.lt_two_pow_self

end HookLean.BitModel.Index
