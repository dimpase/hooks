import HookMathlib.RowDPPolynomial

/-!
# Lexicographic scans of the coefficient table

The lists below enumerate all keys, and separately all permutation
pairs, without repetitions. In the key scan every predecessor obtained
by decreasing just one column occurs earlier, regardless of degree.
-/

namespace HookLean.RowDP

variable {d e n : ℕ}
abbrev Key (e n : ℕ) := Bounded e n × Fin (n+1)

private theorem product_before {A B : Type*} {l : List A} {r : List B}
    {R : A → A → Prop} {S : B → B → Prop} (hl : l.Pairwise R) (hr : r.Pairwise S) :
    (l.product r).Pairwise (fun x y => R x.1 y.1 ∨ x.1 = y.1 ∧ S x.2 y.2) := by
  rw [List.product, List.pairwise_flatMap]
  constructor
  · intro a _
    exact hr.map _ fun _ _ h => Or.inr ⟨rfl,h⟩
  · apply hl.imp
    intro a b h x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl h

/-- Column vectors, generated from their entries in lexicographic order. -/
def grid (n : ℕ) : (r : ℕ) → List (Fin r → Fin (n+1))
  | 0 => [Fin.elim0]
  | r+1 => ((List.finRange (n+1)) ×ˢ (grid n r)).map fun p => Fin.cons p.1 p.2

theorem grid_mem {r : ℕ} (c : Fin r → Fin (n+1)) : c ∈ grid n r := by
  induction r with
  | zero =>
    rw [grid, List.mem_singleton]
    exact funext fun j => j.elim0
  | succ r ih =>
    rw [grid]
    exact List.mem_map.mpr ⟨(c 0, Fin.tail c),
      List.mem_product.mpr ⟨List.mem_finRange _,ih _⟩, Fin.cons_self_tail c⟩

theorem grid_length (n r : ℕ) : (grid n r).length = (n+1)^r := by
  induction r with
  | zero => simp [grid]
  | succ r ih => simp [grid, List.length_product, ih, pow_succ']

private theorem grid_before (n r : ℕ) :
    (grid n r).Pairwise (fun c z => ∃ j, c j < z j) := by
  induction r with
  | zero => simp [grid]
  | succ r ih =>
    rw [grid, List.pairwise_map]
    apply (product_before (List.pairwise_lt_finRange _) ih).imp
    intro a b h
    rcases h with h | ⟨_,j,h⟩
    · exact ⟨0, by simpa using h⟩
    · exact ⟨j.succ, by simpa using h⟩

theorem grid_nodup (n r : ℕ) : (grid n r).Nodup := by
  apply (grid_before n r).imp
  rintro a _ ⟨j,hj⟩ rfl
  exact lt_irrefl _ hj

theorem grid_univ (n r : ℕ) : (grid n r).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun c => List.mem_toFinset.mpr (grid_mem c)

def keys (e n : ℕ) : List (Key e n) :=
  (grid n (2*e)) ×ˢ (List.finRange (n+1))

theorem keys_mem (k : Key e n) : k ∈ keys e n :=
  List.mem_product.mpr ⟨grid_mem _, List.mem_finRange _⟩

theorem keys_nodup (e n : ℕ) : (keys e n).Nodup :=
  (grid_nodup _ _).product (List.nodup_finRange _)

theorem keys_length (e n : ℕ) : (keys e n).length = (n+1)^(2*e+1) := by
  rw [keys, List.length_product, grid_length, List.length_finRange, pow_succ]

def Before (k l : Key e n) : Prop := (∃ j, k.1 j < l.1 j) ∨ k.1 = l.1 ∧ k.2 < l.2

theorem keys_before (e n : ℕ) : (keys e n).Pairwise Before :=
  product_before (grid_before _ _) (List.pairwise_lt_finRange _)

/-- Enumerate permutations by the image of zero and a smaller permutation. -/
def perms : (d : ℕ) → List (Perm d)
  | 0 => [1]
  | d+1 => ((List.finRange (d+1)).product (perms d)).map Equiv.Perm.decomposeFin.symm

theorem perms_mem (σ : Perm d) : σ ∈ perms d := by
  induction d with
  | zero =>
    rw [perms, List.mem_singleton]
    exact Subsingleton.elim _ _
  | succ d ih =>
    rw [perms]
    exact List.mem_map.mpr ⟨Equiv.Perm.decomposeFin σ,
      List.mem_product.mpr ⟨List.mem_finRange _,ih _⟩, Equiv.symm_apply_apply _ _⟩

theorem perms_nodup (d : ℕ) : (perms d).Nodup := by
  induction d with
  | zero => simp [perms]
  | succ d ih =>
    rw [perms]
    exact ((List.nodup_finRange _).product ih).map Equiv.Perm.decomposeFin.symm.injective

def permPairs (d e : ℕ) : List (PermPair d e) := (perms d).product (perms e)

theorem permPairs_nodup (d e : ℕ) : (permPairs d e).Nodup :=
  (perms_nodup d).product (perms_nodup e)

theorem permPairs_univ (d e : ℕ) : (permPairs d e).toFinset = Finset.univ :=
  Finset.eq_univ_of_forall fun _ =>
    List.mem_toFinset.mpr (List.mem_product.mpr ⟨perms_mem _, perms_mem _⟩)

theorem permPairs_length (d e : ℕ) : (permPairs d e).length = d.factorial * e.factorial := by
  rw [← List.toFinset_card_of_nodup (permPairs_nodup d e), permPairs_univ, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

end HookLean.RowDP
