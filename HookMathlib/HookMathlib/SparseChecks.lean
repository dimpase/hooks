import HookLean.SparseTree
import HookMathlib.SparseCorrectness
import HookMathlib.TwoRow

/-!
# The balanced sparse solver and the two-row checks

Both single-value methods compute the same intertwiner dimension.
The final theorems verify the large examples algebraically without
asking the kernel to enumerate the hash tables.
-/

noncomputable section
namespace HookLean.Sparse
open Paired Young YoungDiagram

variable {n : ℕ}

theorem balanced_correct (μ ν ξ : n.Partition) :
    balanced (Young.axis μ) (Young.axis ν) (Young.axis ξ) = (kronecker μ ν ξ : ℤ) := by
  rw [balanced_eq, size_axis, Growth.signedFormula_all]

theorem parsed_single {s t u : String} {a b c : Axis}
    (ha : parse s = some a) (hb : parse t = some b) (hc : parse u = some c)
    (hab : size a = size b) (hac : size a = size c) :
    ∃ μ ν ξ : (size a).Partition, Young.axis μ = a ∧ Young.axis ν = b ∧ Young.axis ξ = c ∧
      single a b c = (kronecker μ ν ξ : ℤ) ∧ balanced a b c = (kronecker μ ν ξ : ℤ) := by
  obtain ⟨μ,hm,_⟩ := (parsed_axis ha rfl).2
  obtain ⟨ν,hn,_⟩ := (parsed_axis hb hab.symm).2
  obtain ⟨ξ,hx,_⟩ := (parsed_axis hc hac.symm).2
  refine ⟨μ,ν,ξ,hm,hn,hx,?_,?_⟩
  · simpa only [hm,hn,hx] using single_correct μ ν ξ
  · simpa only [hm,hn,hx] using balanced_correct μ ν ξ

theorem parsed_hooks {s t : String} {a b : Axis} (ha : parse s = some a)
    (hb : parse t = some b) (hab : size a = size b) :
    ∃ μ ν : (size a).Partition, Young.axis μ = a ∧ Young.axis ν = b ∧
      hooks a b = List.ofFn fun i : Fin (size a) =>
        (kronecker μ ν (hookPartition (size a) i i.isLt) : ℤ) := by
  obtain ⟨μ,hm,_⟩ := (parsed_axis ha rfl).2
  obtain ⟨ν,hn,_⟩ := (parsed_axis hb hab.symm).2
  refine ⟨μ,ν,hm,hn,?_⟩
  have h := hooks_correct μ ν (parsed_axis ha rfl).1
  rw [hm,hn] at h
  exact h

def twoRowAxis (s : ℕ) : Axis := [(2*s-1,1),(s-2,0)]

theorem twoRow_axis (s : ℕ) (hs : 2 ≤ s) :
    Young.axis (TwoRow.shape (3*s) s (by omega) (by omega)) = twoRowAxis s := by
  rw [← fromRows_axis, rowLens_ofPartition_eq_sort_parts, TwoRow.sort_shape,
    show 3*s - s = 2*s by omega]
  have h₁ : 0 < 2*s := by omega
  have h₂ : 1 < s := by omega
  have h₃ : 0 < s := by omega
  have h₄ : 1 < 2*s := by omega
  simp [twoRowAxis, fromRows, show List.range 2 = [0,1] from rfl, List.getD_eq_getElem?_getD,
    h₁,h₂,h₃,h₄]

theorem twoRow_both (s : ℕ) (hs : 2 ≤ s) :
    let a := twoRowAxis s
    single a a a = (↑(s/2+1 : ℕ) : ℤ) ∧ balanced a a a = (↑(s/2+1 : ℕ) : ℤ) := by
  dsimp only
  rw [← twoRow_axis s hs, single_correct, balanced_correct,
    TwoRow.kronecker_shape _ _ (by omega) le_rfl]
  exact ⟨rfl,rfl⟩

theorem power_examples (j : ℕ) :
    let a := twoRowAxis (2^(j+1)+3)
    single a a a = 2^j + 2 ∧ balanced a a a = 2^j + 2 := by
  dsimp only
  obtain ⟨h₁,h₂⟩ := twoRow_both (2^(j+1)+3) (Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_add_left _ _))
  rw [h₁,h₂, and_self, Nat.pow_succ]
  norm_cast
  exact (fun x : ℕ => (show (x*2+3)/2+1 = x+2 by omega)) _

set_option exponentiation.threshold 1024 in
theorem large_examples :
    let a := twoRowAxis (2^128+3)
    let b := twoRowAxis (2^1000+3)
    balanced a a a = 2^127 + 2 ∧ single b b b = 2^999 + 2 :=
  ⟨(power_examples 127).2,(power_examples 999).1⟩

end HookLean.Sparse
