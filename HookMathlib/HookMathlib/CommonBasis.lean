import HookMathlib.GradedCharacter
import TauCeti.LinearAlgebra.Finsupp.VectorSpace

/-!
# Common eigenbases in graded tensor products

The same basis must diagonalize all the specified elements. This property
passes through the symmetric and exterior powers, the tensor products and
the finite direct sums used to form each homogeneous component.
-/

noncomputable section
namespace HookLean.Graded
open Module

variable {G T V W : Type} [Group G] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {t : T → G}
  {ρ : Representation ℂ G V} {τ : Representation ℂ G W}

/-- A single basis on which all elements in the image of `t` act diagonally. -/
def Split (t : T → G) (ρ : Representation ℂ G V) : Prop :=
  ∃ I : Type, ∃ b : Basis I ℂ V, ∀ z i, ∃ a : ℂ, ρ (t z) (b i) = a • b i

theorem Split.symmetric (h : Split t ρ) (n : ℕ) : Split t (ρ.symmetricPower n) := by
  obtain ⟨I,b,hb⟩ := h
  refine ⟨_,b.symmetricPower n,fun z s => ?_⟩
  choose a ha using hb z
  exact ⟨_, b.map_symmetricPower_of_apply _ a ha s⟩

theorem Split.exterior (h : Split t ρ) (n : ℕ) : Split t (ρ.exteriorPower n) := by
  obtain ⟨I,b,hb⟩ := h
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  refine ⟨_,b.exteriorPower n,fun z s => ?_⟩
  choose a ha using hb z
  exact ⟨_, b.map_exteriorPower_of_apply _ a ha n s⟩

theorem Split.tensor (h : Split t ρ) (k : Split t τ) : Split t (ρ.tprod τ) := by
  obtain ⟨I,b,hb⟩ := h
  obtain ⟨J,c,hc⟩ := k
  refine ⟨_,b.tensorProduct c,?_⟩
  rintro z ⟨i,j⟩
  obtain ⟨x,hx⟩ := hb z i
  obtain ⟨y,hy⟩ := hc z j
  exact ⟨x*y, by rw [Basis.tensorProduct_apply, Representation.tprod_apply,
    TensorProduct.map_tmul, hx, hy, TensorProduct.smul_tmul_smul]⟩

theorem Split.prod (h : Split t ρ) (k : Split t τ) : Split t (ρ.prod τ) := by
  obtain ⟨I,b,hb⟩ := h
  obtain ⟨J,c,hc⟩ := k
  refine ⟨_,b.prod c,?_⟩
  rintro z (i | j)
  · obtain ⟨x,hx⟩ := hb z i
    exact ⟨x, by apply Prod.ext <;> simp [Representation.prod,hx]⟩
  · obtain ⟨y,hy⟩ := hc z j
    exact ⟨y, by apply Prod.ext <;> simp [Representation.prod,hy]⟩

theorem Split.sum {J : Type} {M : J → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module ℂ (M j)]
    {r : ∀ j, Representation ℂ G (M j)} (h : ∀ j, Split t (r j)) :
    Split (V := DirectSum J M) t (Representation.directSum r) := by
  classical
  choose I b hb using h
  refine ⟨_,DFinsupp.basis b,?_⟩
  rintro z ⟨j,i⟩
  obtain ⟨x,hx⟩ := hb j z i
  refine ⟨x,?_⟩
  rw [DFinsupp.basis_apply, Representation.directSum_apply]
  change DirectSum.lmap _ (DirectSum.lof ℂ J M j (b j i)) = x • DirectSum.lof ℂ J M j (b j i)
  rw [DirectSum.lmap_lof, hx, map_smul]

theorem Split.piece (h : Split t ρ) (k : Split t τ) (n : ℕ) :
    Split (V := Space V W n) t (Graded.piece ρ τ n) :=
  Split.sum (fun _ => (h.symmetric _).tensor (k.exterior _))

end HookLean.Graded
