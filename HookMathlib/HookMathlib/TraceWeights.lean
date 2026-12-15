import HookMathlib.CommonBasis

/-!
# Extracting weight multiplicities from the trace

For a representation with a common eigenbasis the simultaneous
eigenspace of a character is spanned by exactly the matching basis
vectors. Independence of multiplicative characters makes the resulting
finite expansion of the trace unique, also for an infinite group.
-/

noncomputable section
namespace HookLean.Graded
open Module

variable {G T V I : Type} [Group G] [Group T] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (t : T →* G)

/-- The simultaneous eigenspace of a multiplicative character. -/
def weightSpace (χ : T →* ℂ) : Submodule ℂ V where
  carrier := {v | ∀ z, ρ (t z) v = χ z • v}
  zero_mem' z := by simp
  add_mem' hx hy z := by rw [map_add,hx z,hy z,smul_add]
  smul_mem' a _ hx z := by rw [map_smul,hx z,smul_comm]

variable (b : Basis I ℂ V) (w : I → (T →* ℂ))
  (hw : ∀ z i, ρ (t z) (b i) = w i z • b i)

include hw in
theorem weightSpace_eq (χ : T →* ℂ) :
    weightSpace ρ t χ = Submodule.span ℂ (b '' {i | w i = χ}) := by
  classical
  apply le_antisymm
  · intro x hx
    rw [b.mem_span_image]
    intro i hi
    have hne : (b.repr x) i ≠ 0 := Finsupp.mem_support_iff.mp hi
    show w i = χ
    ext z
    have he : (b.coord i).comp (ρ (t z)) = w i z • b.coord i := by
      apply b.ext
      intro j
      by_cases hij : i = j
      · subst j
        simp [hw]
      · simp [hw, Basis.coord_apply, Basis.repr_self, Ne.symm hij]
    have h := LinearMap.congr_fun he x
    rw [LinearMap.comp_apply, show ρ (t z) x = χ z • x from hx z, map_smul,
      LinearMap.smul_apply, Basis.coord_apply] at h
    exact mul_right_cancel₀ hne h.symm
  · rw [Submodule.span_le]
    rintro _ ⟨i,hi,rfl⟩
    intro z
    exact (hw z i).trans (by rw [show w i = χ from hi])

include hw in
theorem weightSpace_rank [Fintype I] (χ : T →* ℂ) :
    (finrank ℂ (weightSpace ρ t χ) : ℂ) =
      (∑ i, Finsupp.single (w i) (1 : ℂ)) χ := by
  classical
  rw [weightSpace_eq ρ t b w hw, Set.image_eq_range]
  let d := Basis.span (b.linearIndependent.comp
    (fun i : {i | w i = χ} => i.val) Subtype.val_injective)
  erw [finrank_eq_card_basis d]
  rw [Fintype.card_subtype, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Finset.sum_boole, Set.mem_ofPred_eq]

variable [FiniteDimensional ℂ V]

/-- Coefficient extraction from any finite character expansion of the trace. -/
theorem rank_of_trace (h : Split t ρ) (m : (T →* ℂ) →₀ ℂ)
    (hm : ∀ z, Finsupp.linearCombination ℂ (fun ψ : T →* ℂ => (ψ : T → ℂ)) m z =
      ρ.character (t z)) (χ : T →* ℂ) :
    (finrank ℂ (weightSpace ρ t χ) : ℂ) = m χ := by
  classical
  obtain ⟨J,d,hd⟩ := h
  let := FiniteDimensional.fintypeBasisIndex d
  choose a ha using hd
  let u (i : J) : T →* ℂ :=
    { toFun := fun z => a z i
      map_one' := by
        apply smul_left_injective ℂ (d.ne_zero i)
        dsimp only
        rw [← ha, map_one, map_one, one_smul]
        rfl
      map_mul' := by
        intro z y
        apply smul_left_injective ℂ (d.ne_zero i)
        dsimp only
        rw [← ha, map_mul, map_mul, mul_apply_eq_comp, ha, map_smul, ha, mul_smul]
        exact smul_comm _ _ _ }
  have he : m = ∑ i, Finsupp.single (u i) 1 := by
    apply (linearIndependent_monoidHom T ℂ).finsuppLinearCombination_injective
    funext z
    rw [hm, Representation.character, LinearMap.trace_eq_matrix_trace ℂ d,
      Matrix.trace, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.diag_apply, LinearMap.toMatrix_apply, ha, u]
  rw [he]
  exact weightSpace_rank ρ t d u ha χ

end HookLean.Graded
