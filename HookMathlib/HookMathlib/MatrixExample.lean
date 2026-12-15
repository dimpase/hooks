import HookMathlib.PaperExamples
import HookMathlib.HookFormula

/-!
# The five signed summands in Section 1.2

An independent check of the two-by-two matrices. The two second
margins and the bottom right entry distinguish the five possibilities.
-/

noncomputable section
namespace HookLean.Hooks.Example
open Young Polynomial

def coords : Coordinates 1 := ⟨fun _ => 1,fun _ => 1⟩

def plan (k : Fin 4) : Plan 1 3 := (1, fun _ => k)

def term (k l a b c d : Fin 4) : Witness 1 1 3 :=
  (plan k,plan l,fun p => if p.1 = 0 then (if p.2 = 0 then a else b)
    else (if p.2 = 0 then c else d))

/-- Row-major entries, with the two second margins first. -/
def sample : Fin 5 → Witness 1 1 3 :=
  ![term 1 1 2 0 0 1, term 1 1 1 1 1 0, term 1 0 2 0 1 0, term 0 1 2 1 0 0, term 0 0 3 0 0 0]

def key (x : Witness 1 1 3) : Fin 4 × Fin 4 × Fin 4 :=
  (x.1.2 0,x.2.1.2 0,x.2.2 (1,1))

abbrev domain := witnesses 3 coords coords

theorem valid (i : Fin 5) : sample i ∈ domain := by
  rw [mem_witnesses]
  fin_cases i <;> decide +kernel

theorem key_injective {x y : Witness 1 1 3} (hx : x ∈ domain) (hy : y ∈ domain)
    (he : key x = key y) : x = y := by
  have hp (P Q : Plan 1 3) (h : P.2 0 = Q.2 0) : P = Q := by
    apply Prod.ext (Subsingleton.elim _ _)
    exact funext fun i => by rw [Subsingleton.elim i 0, h]
  obtain ⟨hk,hl,hd⟩ := (show x.1.2 0 = y.1.2 0 ∧ x.2.1.2 0 = y.2.1.2 0 ∧
    x.2.2 (1,1) = y.2.2 (1,1) from by simpa [key] using he)
  have hR := hp _ _ hk
  have hS := hp _ _ hl
  have hM : table x = table y := by
    obtain ⟨_,_,_,hr,hc⟩ := mem_witnesses.mp hx
    obtain ⟨_,_,_,hr',hc'⟩ := mem_witnesses.mp hy
    refine table_ext 0 0 (by rw [hr,hr',hR]) (by rw [hc,hc',hS]) ?_
    intro i j hi hj
    have h : ∀ i : Fin (2*1), i ≠ 0 → i = 1 := by decide
    rw [h i hi,h j hj]
    exact congrArg Fin.val hd
  exact Prod.ext hR (Prod.ext hS (funext fun p => Fin.ext (congrFun hM p)))

theorem exhaustive (x : Witness 1 1 3) (hx : x ∈ domain) : ∃ i, sample i = x := by
  have h : ∀ k l d : Fin 4, k.val ≤ 1 → l.val ≤ 1 → d.val ≤ k.val → d.val ≤ l.val →
      ∃ i : Fin 5, key (sample i) = (k,l,d) := by decide +kernel
  obtain ⟨_,hk,hl,hr,hc⟩ := mem_witnesses.mp hx
  have hd : table x (1,1) ≤ (x.1.2 0).val := by
    have he : table x (1,1) ≤ rows (table x) 1 :=
      Finset.single_le_sum (f := fun j => table x (1,j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
    rw [hr] at he
    exact he
  have hd' : table x (1,1) ≤ (x.2.1.2 0).val := by
    have he : table x (1,1) ≤ cols (table x) 1 :=
      Finset.single_le_sum (f := fun i => table x (i,1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 1)
    rw [hc] at he
    exact he
  obtain ⟨i,hi⟩ := h (x.1.2 0) (x.2.1.2 0) (x.2.2 (1,1)) (hk 0) (hl 0) hd hd'
  exact ⟨i,key_injective (valid i) hx hi⟩

theorem distinct : Function.Injective sample := by
  have hh : ∀ i j, key (sample i) = key (sample j) → i = j := by decide +kernel
  exact fun i j he => hh i j (congrArg key he)

theorem signs : (fun i => epsilon coords coords (sample i)) = ![1,1,-1,-1,1] := by
  funext i
  fin_cases i <;> simp [sample, epsilon, term, sign, coords, plan]

theorem statistics :
    (fun i => h (table (sample i))) = ![2,3,2,2,1] ∧
    (fun i => w (table (sample i))) = ![0,0,0,0,0] := by
  constructor <;> funext i <;> fin_cases i <;> decide +kernel

theorem signed_sum :
    ∑ x ∈ domain, C (epsilon coords coords x) * contribution (table x) =
      (1+X) + (1+X)^2 - 2*(1+X) + 1 := by
  symm
  refine Eq.trans (b := ∑ i : Fin 5, C (![1,1,-1,-1,1] i) *
    (X : ℤ[X]) ^ (![0,0,0,0,0] i : ℕ) * (1+X) ^ (![2,3,2,2,1] i - 1 : ℕ)) ?_ ?_
  · rw [Fin.sum_univ_five]
    norm_num
    ring
  refine Finset.sum_bij (fun i _ => sample i) (fun i _ => valid i)
    (fun _ _ _ _ he => distinct he) (fun x hx => ?_) (fun i _ => ?_)
  · obtain ⟨i,hi⟩ := exhaustive x hx
    exact ⟨i,Finset.mem_univ i,hi⟩
  · rw [← signs, ← statistics.1, ← statistics.2, contribution, mul_assoc]

private theorem coords_twoOne :
    (⟨rank twoOne, coordinates twoOne⟩ : Σ d, Coordinates d) = ⟨1,coords⟩ := by
  have hr : rank twoOne = 1 := by rw [rank, ← length_axis, axes_twoOne]; rfl
  have h (i : Fin (rank twoOne)) :
      ((coordinates twoOne).arm i,(coordinates twoOne).leg i) = (1,1) := by
    have h := axes_twoOne
    rw [axis_ofFn] at h
    have hs : List.ofFn (fun j : Fin (rank twoOne) =>
      ((coordinates twoOne).arm j,(coordinates twoOne).leg j)) = [(1,1)] := h
    have hi := congrArg (fun L => L[i.val]?) hs
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at hi
    conv_rhs at hi => rw [show i.val = 0 by omega]
    simpa using hi
  have he : coordinates twoOne = ⟨fun _ => 1,fun _ => 1⟩ := by
    change (⟨(coordinates twoOne).arm,(coordinates twoOne).leg⟩ : Coordinates _) = _
    rw [Coordinates.mk.injEq]
    exact ⟨funext fun i => (Prod.mk.inj (h i)).1,funext fun i => (Prod.mk.inj (h i)).2⟩
  rw [he,hr]
  rfl

/-- Direct evaluation of the signed matrices, compared to the three
actual Specht multiplicities in the example. -/
theorem hook_polynomial_twoOne :
    series 3 (hookValue twoOne twoOne) = 1 + X + X^2 := by
  rw [hook_polynomial twoOne twoOne (by decide)]
  let P (v : Σ d, Coordinates d) := ∑ x ∈ witnesses 3 v.2 v.2,
    C (epsilon v.2 v.2 x) * contribution (table x)
  change P ⟨rank twoOne, coordinates twoOne⟩ = _
  rw [coords_twoOne]
  exact signed_sum.trans (by ring)

end HookLean.Hooks.Example
