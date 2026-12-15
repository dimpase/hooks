import HookMathlib.ClassSize
import HookMathlib.MarginLists
import Mathlib.GroupTheory.Perm.Fin

/-!
# Each generated plan is an individual signed permutation

The recursive routine inserts the first leg in every possible slot.
Deleting the slot of zero from a permutation leaves the permutation of
the remaining legs, and insertion at slot i changes the sign by (-1)^i.
Strictly decreasing leg lengths then distinguish the resulting axes.
Together with the factorial length this gives an equivalence of positions,
independent of the determinant or character identities.
-/

noncomputable section
namespace HookLean.Young
open Equiv Paired

private theorem place_ofFn {d : ℕ} (q : Fin (d+1) → ℕ) (i : Fin (d+1)) (k : ℕ) :
    (k+i.val,List.ofFn q) ∈ place (q i) k (List.ofFn fun j => q (i.succAbove j)) := by
  induction d generalizing k with
  | zero =>
    have hi : i = 0 := Fin.ext (by omega)
    simp [hi,List.ofFn_succ,place]
  | succ d ih =>
    cases i using Fin.cases with
    | zero => simp [place]
    | succ i =>
      rw [List.ofFn_succ (f := fun j => q (i.succ.succAbove j))]
      simp only [Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, place, List.mem_cons,
        List.mem_map, Fin.val_succ]
      refine Or.inr ⟨_,ih (fun j => q j.succ) i (k+1),?_⟩
      rw [List.ofFn_succ (f := q)]
      simp only [Prod.mk.injEq,and_true]
      omega

/-- Place every leg in the row assigned by the permutation. This part
does not use distinctness of the lengths. -/
private theorem orders_position {d : ℕ} (q : Fin d → ℕ) (σ : Perm (Fin d)) :
    ∃ k, (k,List.ofFn (fun i => q (σ.symm i))) ∈ orders (List.ofFn q) ∧
      (-1 : ℤ)^k = (Perm.sign σ : ℤ) := by
  induction d with
  | zero =>
    have he : σ = 1 := Subsingleton.elim _ _
    exact ⟨0,by simp [orders],by simp [he]⟩
  | succ d ih =>
    cases d with
    | zero =>
      have he : σ = 1 := Equiv.ext fun i => Fin.ext (by omega)
      exact ⟨0,by simp [he, List.ofFn_succ, orders, place]; rfl,by simp [he]⟩
    | succ d =>
      obtain ⟨⟨i,τ⟩,rfl⟩ := Perm.decomposeFin'.symm.surjective σ
      rw [Perm.decomposeFin'_symm]
      obtain ⟨k,hk,hs⟩ := ih (fun j => q j.succ) τ
      refine ⟨k+i.val,?_,?_⟩
      · rw [List.ofFn_succ (f := q), orders]
        apply List.mem_flatMap.mpr
        refine ⟨_,hk,?_⟩
        have he (j : Fin (d+1)) :
            (Perm.decomposeFin'Symm i τ).symm (i.succAbove j) = (τ.symm j).succ := by
          simpa only [Equiv.apply_symm_apply] using
            Perm.decomposeFin'Symm_symm_succAbove i τ (τ.symm j)
        simpa only [Perm.decomposeFin'Symm_symm_eq_zero, he] using
          place_ofFn (fun j => q ((Perm.decomposeFin'Symm i τ).symm j)) i k
      · rw [pow_add, hs, Perm.sign_decomposeFin'Symm, mul_comm]
        simp

variable {n : ℕ} {μ : Nat.Partition n}

theorem permuted_injective (μ : Nat.Partition n) : Function.Injective (permuted μ) := by
  have hl : Function.Injective (coordinates μ).leg := by
    rw [← List.nodup_ofFn]
    have h := (decreasing_legs μ).imp (fun {x y} h => ne_of_gt h)
    rw [axis_ofFn, List.map_ofFn] at h
    exact h
  intro σ τ he
  rw [permuted, permuted,List.ofFn_inj] at he
  exact Equiv.ext fun i => hl (congrArg Prod.snd (congrFun he i))

theorem permutation_mem (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) :
    ∃ k, (k,permuted μ σ) ∈ plans (axis μ) ∧ (-1 : ℤ)^k = (Perm.sign σ : ℤ) := by
  obtain ⟨k,hk,hs⟩ := orders_position (coordinates μ).leg σ.symm
  rw [Equiv.symm_symm] at hk
  rw [Perm.sign_symm] at hs
  refine ⟨k,?_,hs⟩
  rw [plans,axis_ofFn,List.map_ofFn,List.map_ofFn]
  refine List.mem_map.mpr ⟨_,hk,?_⟩
  refine Prod.ext rfl ?_
  change (List.ofFn (coordinates μ).arm).zip
    (List.ofFn (fun i => (coordinates μ).leg (σ i))) = permuted μ σ
  apply List.ext_getElem
  · simp [permuted]
  · intro i hi hj
    simp [permuted]

abbrev PlanIndex (μ : Nat.Partition n) := Fin (plans (axis μ)).length

def signedPlan (u : ℕ × Axis) : ℤ × Axis := ((-1 : ℤ)^u.1,u.2)

private theorem exists_index (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) :
    ∃ i : PlanIndex μ,
      signedPlan ((plans (axis μ)).get i) = ((Perm.sign σ : ℤ),permuted μ σ) := by
  obtain ⟨k,hk,hs⟩ := permutation_mem μ σ
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hk
  exact ⟨i,by rw [hi]; exact Prod.ext hs rfl⟩

/-- The permutation occupying each position in the executable plan list
is determined by its leg lengths. The length count gives surjectivity. -/
def planPositions (μ : Nat.Partition n) : Perm (Fin (rank μ)) ≃ PlanIndex μ :=
  Equiv.ofBijective (fun σ => (exists_index μ σ).choose) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro σ τ he
      have h := (exists_index μ σ).choose_spec
      change (exists_index μ σ).choose = (exists_index μ τ).choose at he
      rw [he,(exists_index μ τ).choose_spec] at h
      exact permuted_injective μ (congrArg Prod.snd h.symm)
    · simp only [Fintype.card_perm,Fintype.card_fin,PlanIndex,plans_length,
        length_axis,Symmetric.fact_eq,rank]

theorem planPositions_spec (μ : Nat.Partition n) (σ : Perm (Fin (rank μ))) :
    signedPlan ((plans (axis μ)).get (planPositions μ σ)) =
      ((Perm.sign σ : ℤ),permuted μ σ) :=
  (exists_index μ σ).choose_spec

/-- Reindex a sum over one plan list with any weight. -/
theorem sum_plan_positions (μ : Nat.Partition n) (f : ℕ × Axis → ℤ) :
    ((plans (axis μ)).map f).sum =
      ∑ σ, f ((plans (axis μ)).get (planPositions μ σ)) := by
  rw [← Fin.sum_univ_fun_getElem]
  exact (Equiv.sum_comp (planPositions μ) (fun i => f ((plans (axis μ)).get i))).symm

private theorem sum_pairs {A B : Type} (xs : List A) (ys : List B) (f : A × B → ℤ) :
    ((pairs xs ys).map f).sum =
      (xs.map fun x => (ys.map fun y => f (x,y)).sum).sum := by
  unfold pairs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_map,
      List.map_cons,List.sum_cons,ih]
    rfl

/-- Pointwise reindexing for an arbitrary integer summand. This covers
the carry, matrix and array sums without using a character formula. -/
theorem sumPlans_permutations (μ ν ξ : Nat.Partition n) (F : Axis → Axis → Axis → ℤ) :
    sumPlans (axis μ) (axis ν) (axis ξ) F =
      ∑ σ : Perm (Fin (rank μ)), ∑ τ : Perm (Fin (rank ν)), ∑ π : Perm (Fin (rank ξ)),
        (Perm.sign σ : ℤ) * (Perm.sign τ : ℤ) * (Perm.sign π : ℤ) *
          F (permuted μ σ) (permuted ν τ) (permuted ξ π) := by
  unfold sumPlans
  simp only [sum_pairs, sum_plan_positions]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ =>
    Finset.sum_congr rfl fun π _ => ?_
  rw [pow_add, pow_add]
  have h (δ : Nat.Partition n) (ρ : Perm (Fin (rank δ))) :=
    Prod.mk.inj (planPositions_spec δ ρ)
  rw [(h μ σ).1,(h ν τ).1,(h ξ π).1,(h μ σ).2,(h ν τ).2,(h ξ π).2]

end HookLean.Young
