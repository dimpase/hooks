import HookMathlib.SemigroupModel
import TauCeti.RepresentationTheory.Symmetric.Specht.Module

/-!
# Row words of tabloids and simultaneous relabeling

A tabloid is determined by the row of each label. Three such words up to
simultaneous permutation are determined by the multiplicities of the
triples of row numbers. These multiplicities form the exponent of the
associated orbit monomial.
-/

noncomputable section
namespace HookLean.Semigroup
open TauCeti YoungTableau YoungDiagram Equiv

abbrev Tab (D : YoungDiagram) := Perm (Fin D.card) ⧸ youngSubgroup (shapePartition D)

variable {D : YoungDiagram} {n : ℕ}

def tabRow (x : Tab D) : Fin D.card → ℕ :=
  (tabloid_surjective x).choose.rowIndex

theorem tabRow_tableau (s : YoungTableau D) : tabRow s.tabloid = s.rowIndex :=
  tabloid_eq_iff_rowIndex_eq.mp (tabloid_surjective s.tabloid).choose_spec

theorem tabRow_injective : Function.Injective (tabRow (D := D)) := by
  intro x y h
  obtain ⟨s,rfl⟩ := tabloid_surjective x
  obtain ⟨t,rfl⟩ := tabloid_surjective y
  rw [tabRow_tableau, tabRow_tableau] at h
  exact tabloid_eq_iff_rowIndex_eq.mpr h

theorem tabRow_smul (g : Perm (Fin D.card)) (x : Tab D) (k : Fin D.card) :
    tabRow (g • x) k = tabRow x (g⁻¹ k) := by
  obtain ⟨s,rfl⟩ := tabloid_surjective x
  rw [← tabloid_relabel, tabRow_tableau, rowIndex_relabel, tabRow_tableau]

/-- The relabeling used in the definition of the partition-indexed Specht module. -/
def label (μ : Nat.Partition n) : Fin n ≃ Fin (ofPartition μ).card :=
  finCongr (card_ofPartition μ).symm

def move (μ : Nat.Partition n) (g : Perm (Fin n)) (x : Tab (ofPartition μ)) :
    Tab (ofPartition μ) := (label μ).permCongr g • x

theorem move_inj (μ : Nat.Partition n) (g : Perm (Fin n)) :
    Function.Injective (move μ g) := by
  intro x y h
  have hh := congrArg (fun z : Tab (ofPartition μ) => ((label μ).permCongr g)⁻¹ • z) h
  simpa only [move, inv_smul_smul] using hh

def word (μ : Nat.Partition n) (x : Tab (ofPartition μ)) (i : Fin n) : ℕ :=
  tabRow x (label μ i)

theorem word_injective (μ : Nat.Partition n) : Function.Injective (word μ) := by
  intro x y h
  apply tabRow_injective
  funext i
  obtain ⟨i,rfl⟩ := (label μ).surjective i
  exact congrFun h i

theorem word_move (μ : Nat.Partition n) (g : Perm (Fin n)) (x : Tab (ofPartition μ))
    (i : Fin n) : word μ (move μ g x) (g i) = word μ x i := by
  have he : label μ (g i) = (label μ).permCongr g (label μ i) := by
    rw [permCongr_apply, symm_apply_apply]
  rw [word, move, tabRow_smul, he, word]
  exact congrArg (tabRow x) (Equiv.symm_apply_apply _ _)

variable (μ ν ξ : Nat.Partition n)

abbrev Tabs := Tab (ofPartition μ) × Tab (ofPartition ν) × Tab (ofPartition ξ)

def permute (g : Perm (Fin n)) (x : Tabs μ ν ξ) : Tabs μ ν ξ :=
  (move μ g x.1, move ν g x.2.1, move ξ g x.2.2)

theorem permute_inj (g : Perm (Fin n)) : Function.Injective (permute μ ν ξ g) := by
  intro x y h
  simp only [permute, Prod.mk.injEq, (move_inj μ g).eq_iff, (move_inj ν g).eq_iff,
    (move_inj ξ g).eq_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

def colors (x : Tabs μ ν ξ) (i : Fin n) : Color :=
  (word μ x.1 i, word ν x.2.1 i, word ξ x.2.2 i)

theorem colors_injective : Function.Injective (colors μ ν ξ) := by
  intro x y h
  refine Prod.ext (word_injective μ (funext fun i => ?_))
    (Prod.ext (word_injective ν (funext fun i => ?_))
      (word_injective ξ (funext fun i => ?_)))
  · exact congrArg (fun z : Color => z.1) (congrFun h i)
  · exact congrArg (fun z => z.2.1) (congrFun h i)
  · exact congrArg (fun z => z.2.2) (congrFun h i)

theorem colors_permute (g : Perm (Fin n)) (x : Tabs μ ν ξ) (i : Fin n) :
    colors μ ν ξ (permute μ ν ξ g x) (g i) = colors μ ν ξ x i := by
  simp only [colors, permute, word_move]

def counts (x : Tabs μ ν ξ) : Exponent :=
  ∑ i, Finsupp.single (colors μ ν ξ x i) 1

theorem counts_apply (x : Tabs μ ν ξ) (c : Color) :
    counts μ ν ξ x c = Fintype.card {i // colors μ ν ξ x i = c} := by
  simp only [counts, Finset.sum_apply', Finsupp.single_apply, Finset.sum_boole, Nat.cast_id,
    Fintype.card_subtype]

theorem counts_permute (g : Perm (Fin n)) (x : Tabs μ ν ξ) :
    counts μ ν ξ (permute μ ν ξ g x) = counts μ ν ξ x := by
  exact Fintype.sum_equiv g.symm _ _ fun i => by
    rw [← colors_permute μ ν ξ g x (g.symm i), apply_symm_apply]

theorem counts_complete (x y : Tabs μ ν ξ) (h : counts μ ν ξ x = counts μ ν ξ y) :
    ∃ g, permute μ ν ξ g x = y := by
  let e : ∀ c, {i // colors μ ν ξ x i = c} ≃ {i // colors μ ν ξ y i = c} := fun c =>
    Fintype.equivOfCardEq (by rw [← counts_apply, ← counts_apply, h])
  let g := Equiv.ofFiberEquiv e
  refine ⟨g, colors_injective μ ν ξ ?_⟩
  funext i
  obtain ⟨i,rfl⟩ := g.surjective i
  rw [colors_permute]
  exact (Equiv.ofFiberEquiv_map e i).symm

end HookLean.Semigroup
