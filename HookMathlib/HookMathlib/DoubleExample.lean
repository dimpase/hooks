import HookMathlib.ExtremalWitness
import HookMathlib.DoubleLossTerms
import HookMathlib.LossMiddle

/-!
# Counting every inner partition in the numerical example

For an inner partition containing the square, fix the total size `s` of
the two row extensions. The shorter extension ranges through the interval
from `s - 2*m` (truncated at zero) to `min m (s/2)`. The two column
extensions have the same description, independently. Convolution counts
all such inner partitions, including those with zero skew pairing.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram Finset

namespace InnerCount

variable {m k : ℕ}

/-- Choices for the shorter of two extension lengths adding up to `s`. -/
abbrev Segment (m s : ℕ) := ↥(Icc (s-2*m) (min m (s/2)))

def ways (m s : ℕ) := min m (s/2) + 1 - (s-2*m)

abbrev Pairs (m k : ℕ) := Σ s : Fin (k+1), Segment m s.val × Segment m (k-s.val)

theorem card_pairs (m k : ℕ) :
    Nat.card (Pairs m k) = ∑ s ∈ range (k+1), ways m s * ways m (k-s) := by
  rw [Nat.card_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun s _ => ?_
  simp only [Fintype.card_prod, Nat.card_eq_fintype_card, Segment, Fintype.card_coe,
    Nat.card_Icc, ways]

def lengths (a : Pairs m k) (p : Side 2) : ℕ :=
  if p.1 then
    if p.2 = 0 then k-a.1.val-a.2.2.val else a.2.2.val
  else
    if p.2 = 0 then a.1.val-a.2.1.val else a.2.1.val

private theorem lengths_injective : Function.Injective (lengths (m := m) (k := k)) := by
  rintro ⟨s,x,y⟩ ⟨t,u,v⟩ h
  have hs : s = t := by
    have hx := mem_Icc.mp x.property
    have hu := mem_Icc.mp u.property
    have h₀ := congrFun h (false,0)
    have h₁ := congrFun h (false,1)
    simp [lengths] at h₀ h₁
    exact Fin.ext (by omega)
  subst t
  have hx : x = u := Subtype.ext (congrFun h (false,1))
  have hy : y = v := Subtype.ext (congrFun h (true,1))
  subst u v
  rfl

def extensions (a : Pairs m k) : Ends 2 where
  len := lengths a
  anti b := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | h
    · exact le_rfl
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    have hx := mem_Icc.mp a.2.1.property
    have hy := mem_Icc.mp a.2.2.property
    cases b <;> simp [lengths] <;> omega

theorem extensions_size (a : Pairs m k) : (extensions a).size = k+4 := by
  have hx := mem_Icc.mp a.2.1.property
  have hy := mem_Icc.mp a.2.2.property
  simp [Ends.size, Fin.sum_univ_two, extensions, lengths]
  omega

theorem extensions_le (a : Pairs m k) :
    (extensions a).diagram ≤ ofPartition (fourEqual m) := by
  rw [fourEqual, Ends.of_shape]
  refine le_of_line_le (Ends.rank_diagram _) fun p => ?_
  rw [Ends.line_eq, Ends.line_eq]
  have hx := mem_Icc.mp a.2.1.property
  have hy := mem_Icc.mp a.2.2.property
  rcases p with ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [extensions, lengths, stairEnds] <;> omega

abbrev Kept (m k : ℕ) :=
  {α : (k+4).Partition // ofPartition α ≤ ofPartition (fourEqual m) ∧ (1,1) ∈ ofPartition α}

def shape (a : Pairs m k) : Kept m k :=
  ⟨(extensions a).shape (extensions_size a), by
    rw [Ends.of_shape]
    exact ⟨extensions_le a, (mk_mem_iff_lt_durfeeSize _ _).mpr
      (by rw [Ends.rank_diagram]; decide)⟩⟩

private theorem shape_injective : Function.Injective (shape (m := m) (k := k)) := by
  intro a b h
  have he := congrArg (fun x : Kept m k => ofPartition x.val) h
  simp only [shape, Ends.of_shape] at he
  apply lengths_injective
  funext p
  simpa only [Ends.extension_eq, extensions] using congrArg (fun D => extension D p) he

private theorem lengths_exist (l : Side 2 → ℕ)
    (hsize : 2^2 + (l (false,0) + l (false,1)) + (l (true,0) + l (true,1)) = k+4)
    (ha : ∀ b, l (b,1) ≤ l (b,0)) (hle : ∀ p, l p ≤ (stairEnds 2 m).len p) :
    ∃ a : Pairs m k, lengths a = l := by
  have h₀ := ha false
  have h₁ := ha true
  have hx := hle (false,0)
  have hy := hle (false,1)
  have hu := hle (true,0)
  have hv := hle (true,1)
  simp [stairEnds] at hx hy hu hv
  let s : Fin (k+1) := ⟨l (false,0) + l (false,1), by omega⟩
  refine ⟨⟨s, ⟨l (false,1), mem_Icc.mpr (by dsimp [s]; omega)⟩,
    ⟨l (true,1), mem_Icc.mpr (by dsimp [s]; omega)⟩⟩, ?_⟩
  funext ⟨b,i⟩
  cases b <;> fin_cases i <;> simp [lengths, s]
  omega

private theorem shape_surjective : Function.Surjective (shape (m := m) (k := k)) := by
  rintro ⟨α,hle,hmem⟩
  have hr : rank α = 2 := Loss.rank_two_of_mem (rank_fourEqual m) hle hmem
  let E := ends 2 (ofPartition α)
  have hsize : E.size = k+4 := ends_size _ hr
  simp only [Ends.size, Fin.sum_univ_two] at hsize
  have hle' (p : Side 2) : E.len p ≤ (stairEnds 2 m).len p := by
    rw [fourEqual, Ends.of_shape] at hle
    rw [← (stairEnds 2 m).extension_eq p]
    exact Nat.sub_le_sub_right (line_mono hle p) 2
  obtain ⟨a,ha⟩ := lengths_exist E.len hsize (fun b => E.anti b (by decide)) hle'
  refine ⟨a, Subtype.ext (ofPartition_injective ?_)⟩
  simp only [shape, Ends.of_shape]
  apply eq_of_line_eq (Ends.rank_diagram _) hr
  intro p
  rw [Ends.line_eq]
  change 2 + lengths a p = _
  rw [ha]
  exact Nat.add_sub_of_le (rank_le_line hr p)

/-- Convolve the two lists of extensions to count shapes retaining the square. -/
theorem card_kept (m k : ℕ) :
    Nat.card (Kept m k) = ∑ s ∈ range (k+1), ways m s * ways m (k-s) :=
  (Nat.card_eq_of_bijective shape ⟨shape_injective, shape_surjective⟩).symm.trans (card_pairs m k)

abbrev Cut (m k : ℕ) :=
  {α : (k+4).Partition // ofPartition α ≤ ofPartition (fourEqual m) ∧ (1,1) ∉ ofPartition α}

theorem card_split (m k : ℕ) :
    Nat.card {α : (k+4).Partition // ofPartition α ≤ ofPartition (fourEqual m)} =
      Nat.card (Kept m k) + Nat.card (Cut m k) := by
  classical
  let p (α : (k+4).Partition) := ofPartition α ≤ ofPartition (fourEqual m)
  let q (α : (k+4).Partition) := (1,1) ∈ ofPartition α
  let e := (Equiv.sumCompl (fun α : {α // p α} => q α.val)).symm.trans
    (Equiv.sumCongr (Equiv.subtypeSubtypeEquivSubtypeInter p q)
      (Equiv.subtypeSubtypeEquivSubtypeInter p (fun α => ¬ q α)))
  exact (Nat.card_congr e).trans Nat.card_sum

private theorem first_length (m : ℕ) (b : Bool) :
    line (ofPartition (fourEqual m)) (b,(0 : Fin 2)) = 2 + 2*m := by
  simp [fourEqual, Ends.line_eq, stairEnds]

theorem no_cut (hk : 4*m ≤ k) : Nat.card (Cut m k) = 0 := by
  have h : IsEmpty (Cut m k) := by
    constructor
    rintro ⟨α,hle,hcell⟩
    have hs := (card_ofPartition α).symm.trans (ofPartition α).card_eq_sum_hookLength_diag
    have hr : (ofPartition α).durfeeSize ≤ 1 :=
      le_of_not_gt (mt ((mk_mem_iff_lt_durfeeSize _ _).mpr) hcell)
    have h₁ : (ofPartition α).rowLen 0 ≤ 2 + 2*m :=
      (line_mono hle (false,(0 : Fin 2))).trans_eq (first_length m false)
    have h₂ : (ofPartition α).colLen 0 ≤ 2 + 2*m :=
      (line_mono hle (true,(0 : Fin 2))).trans_eq (first_length m true)
    rcases (show (ofPartition α).durfeeSize = 0 ∨ (ofPartition α).durfeeSize = 1 by omega)
      with h | h <;>
      simp only [h, range_zero, sum_empty, range_one, sum_singleton, hookLength_def,
        armLength_def, legLength_def] at hs <;> omega
  simp

theorem last_cut (hk : k+4 = 4*m+3) : Nat.card (Cut m k) = 1 := by
  have hline (b : Bool) : line (ofPartition (fourEqual m)) (b,(1 : Fin 2)) = m+2 := by
    simp [fourEqual, Ends.line_eq, stairEnds, Nat.add_comm]
  unfold Cut
  rw [show k+4 = 6*m+4-(2*m+1) by omega]
  obtain ⟨α,hα,hu⟩ :=
    Loss.missing_unique (rank_fourEqual m) (m := m) (hline false) (hline true)
  exact Nat.card_eq_one_iff_exists.mpr ⟨⟨α,hα⟩, fun y => Subtype.ext (hu _ y.property)⟩

end InnerCount

open InnerCount

theorem subdiagrams_twenty :
    Nat.card {α : (64-20).Partition // ofPartition α ≤ ofPartition (fourEqual 10)} = 1081 := by
  rw [card_split 10 40, no_cut (by decide), card_kept]
  norm_num [sum_range_succ, ways]

theorem subdiagrams_twenty_one :
    Nat.card {α : (64-21).Partition // ofPartition α ≤ ofPartition (fourEqual 10)} = 1131 := by
  rw [card_split 10 39, last_cut (by decide), card_kept]
  norm_num [sum_range_succ, ways]

end HookLean.Young
