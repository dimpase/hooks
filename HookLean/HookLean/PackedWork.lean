import HookLean.PackedBitCore
import HookLean.OutputBound

/-!
# Charges for the balanced algorithm including its leaves

The width at a leaf depends only on the ranks. A different price
schedule applies to the outer sum at the output width. Inside the tree
the charge depends on the precision of each particular node.
-/

namespace HookLean.Packed
open Paired Dense StateBound TreeWork

variable (p out : Prices) (price : Nat → Nat) (k : Nat) (hk : 0 < k)
include hk

/-- One permutation triple. The additional fields of the answer count
initializations and scans, internal products, and final scalar operations. -/
def runTerm (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Int × Nat :=
  (runStored p out (fun q => tree q price) k hk (Bits.encodeAxis (bits n) a)
    (Bits.encodeAxis (bits n) b) (Bits.encodeAxis (bits n) c) n 0).1

theorem runTerm_eq (a b c : Axis) (n : Nat) :
    runTerm p out price k hk a b c n =
      ((TreeWork.term price k hk a b c n).1,
        (leaves p (8*k^2) (system a.length b.length c.length) (rhs a b c) (bits n)).2 +
        (TreeWork.term price k hk a b c n).2 + finishCost out) := by
  have he := leaves_result p _ (system a.length b.length c.length) (rhs a b c)
    (width_pos hk) (bits n)
  unfold leaves at he
  simp only [runTerm, runStored_encode, runNat, execute, he, tree_encode, Prod.map,
    id_eq, decode_encode, TreeWork.term, withSign_eq, phase, leaves]

/-- Sign the terms by parity, then accumulate them in the enumeration order. -/
def signed (k : Nat) (hk : 0 < k) (n : Nat) (s : PlanTriple) : Int × Nat :=
  let v := runTerm p out price k hk s.1.2 s.2.1.2 s.2.2.2 n
  (withSign (s.1.1 + s.2.1.1 + s.2.2.1) v.1, v.2)

def solve (k : Nat) (hk : 0 < k) (a b c : Axis) (n : Nat) : Int × Nat :=
  let terms := (pairs (plans a) (pairs (plans b) (plans c))).map (signed p out price k hk n)
  ((terms.map Prod.fst).sum, (terms.map Prod.snd).sum)

theorem solve_result (a b c : Axis) (n : Nat) :
    (solve p out price k hk a b c n).1 = sumPlans a b c (fun x y z => matrixTerm k hk x y z n) := by
  simp only [solve, signed, runTerm_eq, TreeWork.term_result, List.map_map, Function.comp_def,
    withSign_eq, sumPlans]

theorem signed_eq_signedNat (n : Nat) :
    signed p out price k hk n = signedNat p out (fun q => tree q price) k hk n := by
  funext s
  simp only [signed, runTerm, runStored_encode, signedNat]

/-- The binary implementation agrees with the natural-input algorithm.
No input conversions are performed by `solveBits`. -/
theorem solveBits_result (a b c : Axis) (n w : Nat) :
    (solveBits p out price k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n w).1 = (solve p out price k hk a b c n).1 := by
  simp only [solveBits, solveWith_encode, solve, signed_eq_signedNat, Bits.planTriples]

theorem solveBits_le (a b c : Axis) (n w : Nat) (hw : 32 * bits n ≤ w) :
    (solveBits p out price k hk (Bits.encodeAxis (bits n) a) (Bits.encodeAxis (bits n) b)
      (Bits.encodeAxis (bits n) c) n w).2 ≤
      PlanWork.setup a b c * w + (solve p out price k hk a b c n).2 := by
  simp only [solveBits, solveWith_encode, solve, signed_eq_signedNat, Bits.planTriples]
  exact Nat.add_le_add_right (Bits.triples_setup_le (bits n) w (Nat.succ_pos _) hw a b c) _

/-- Each partial sum has precisely the same width bound as in the
stored vector algorithm. -/
theorem signed_width (a b c : Axis) (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k)
    (n : Nat) (hn : n ≠ 0) (ha : size a = n) (hb : size b = n) (hc : size c = n)
    {ps : List PlanTriple} (hs : ps.Sublist (pairs (plans a) (pairs (plans b) (plans c)))) :
    bits ((ps.map (signed p out price k hk n)).map Prod.fst).sum.natAbs + 1 ≤
      OutputBound.width k n := by
  have heq : (ps.map (signed p out price k hk n)).map Prod.fst =
      ps.map (signedTerm k n) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro s hs'
    obtain ⟨hx,hyz⟩ := mem_pairs (hs.subset hs')
    obtain ⟨hy,hz⟩ := mem_pairs hyz
    have h₁ := Nat.le_trans (Nat.le_of_eq (plan_rank hx)) hd
    have h₂ := Nat.le_trans (Nat.le_of_eq (plan_rank hy)) he
    have h₃ := Nat.le_trans (Nat.le_of_eq (plan_rank hz)) hf
    simp only [Function.comp_def, signed, signedTerm, runTerm_eq, TreeWork.term_result]
    rw [matrixTerm_correct k hk _ _ _ h₁ h₂ h₃ n hn ((plan_size hx).trans ha)
      ((plan_size hy).trans hb) ((plan_size hz).trans hc),
      Dense.contribution_correct k hk _ _ _ h₁ h₂ h₃]
  rw [heq]
  exact OutputBound.single_width hk a b c hd he hf n hs

/-- All rank-independent digit factors are displayed separately. -/
def perPlan (C N L : Nat) :=
  (p.slot + p.parent N)*L + scalarFactor C N L + finishCost out

theorem runTerm_le_at (C : Nat) (a b c : Axis) (n : Nat)
    (hp : FastAt price C (bits n))
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    (runTerm p out price k hk a b c n).2 ≤
      (16*k^2)^(18*k) * perPlan p out C (8*k^3+3*k) (bits n) := by
  have hs := state_count _ _ _ k hk hd he hf
  have ht := temporary_state_count _ _ _ k hk hd he hf
  have hle := leaves_le p _ (system a.length b.length c.length) (rhs a b c) (width_pos hk) (bits n)
  have hbound := Nat.mul_le_mul hs ht
  have hfit : (16*k^2)^(6*k) * (16*k^2)^(6*k) ≤ (16*k^2)^(18*k) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos hk)) (by omega)
  have hc := column_count _ _ _ k hd he hf
  have hinit := Nat.le_trans hle (Nat.mul_le_mul_right _ (Nat.mul_le_mul
    (Nat.le_trans hbound hfit) (Nat.add_le_add_left (p.parent_mono hc) p.slot)))
  rw [Nat.mul_assoc _ _ (bits n)] at hinit
  have htree := Nat.le_trans (TreeWork.term_work_at price C k hk a b c hd he hf n hp)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 3))
  rw [← Nat.pow_mul (16*k^2), show 6*k*3 = 18*k by omega] at htree
  rw [runTerm_eq, perPlan, Nat.mul_add ((16*k^2)^(18*k)), Nat.mul_add ((16*k^2)^(18*k))]
  exact Nat.add_le_add (Nat.add_le_add hinit htree)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos hk))))

theorem runTerm_le (C : Nat) (hp : Fast price C) (a b c : Axis) (n : Nat)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    (runTerm p out price k hk a b c n).2 ≤
      (16*k^2)^(18*k) * perPlan p out C (8*k^3+3*k) (bits n) :=
  runTerm_le_at p out price k hk C a b c n (hp.atLength _) hd he hf

/-- Balanced charge on the actual list of plans. The leaf term is linear
in the digit count and includes one full initialization per incoming carry. -/
theorem solve_le_at (C : Nat) (a b c : Axis) (n : Nat)
    (hp : FastAt price C (bits n))
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    (solve p out price k hk a b c n).2 ≤
      2^(72*k + bits k*(39*k)) * perPlan p out C (8*k^3+3*k) (bits n) := by
  rw [solve]
  simp only [List.map_map, Function.comp_def, signed]
  apply Nat.le_trans (sum_map_le _ _ ((16*k^2)^(18*k) *
    perPlan p out C (8*k^3+3*k) (bits n)) ?_)
  · rw [triple_count, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (rank_factor _ _ _ k 18 hk hd he hf)
  · intro s hs
    obtain ⟨hx,hyz⟩ := mem_pairs hs
    obtain ⟨hy,hz⟩ := mem_pairs hyz
    exact runTerm_le_at p out price k hk C _ _ _ n hp
      (by rw [plan_rank hx]; exact hd) (by rw [plan_rank hy]; exact he) (by rw [plan_rank hz]; exact hf)

theorem solve_le (C : Nat) (hp : Fast price C) (a b c : Axis) (n : Nat)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    (solve p out price k hk a b c n).2 ≤
      2^(72*k + bits k*(39*k)) * perPlan p out C (8*k^3+3*k) (bits n) :=
  solve_le_at p out price k hk C a b c n (hp.atLength _) hd he hf

end HookLean.Packed
