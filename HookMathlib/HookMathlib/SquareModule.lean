import HookMathlib.GradedCharacter

/-!
# The three special linear groups of Section 9.1

Each factor acts on a separate copy of the standard two-dimensional space.
We compute the graded character on all triples of diagonal matrices.
-/

noncomputable section
namespace HookLean.Young.Torus
open HookLean.Graded PowerSeries
open scoped TensorProduct

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℂ
abbrev Group3 := SL × SL × SL
abbrev Standard := Fin 2 → ℂ
abbrev Parameters := ℂˣ × ℂˣ × ℂˣ

def standard : Representation ℂ SL Standard where
  toFun g := g.val.mulVecLin
  map_one' := Matrix.mulVecLin_one
  map_mul' g h := Matrix.mulVecLin_mul g.val h.val

def U : Representation ℂ Group3 Standard := standard.comp (MonoidHom.fst SL _)
def V : Representation ℂ Group3 Standard :=
  standard.comp ((MonoidHom.fst SL SL).comp (MonoidHom.snd SL _))
def W : Representation ℂ Group3 Standard :=
  standard.comp ((MonoidHom.snd SL SL).comp (MonoidHom.snd SL _))

def symGenerators := U.tprod (V.tprod W)
def extGenerators :=
  (U.symmetricPower 2).prod ((V.symmetricPower 2).prod (Representation.trivial ℂ Group3 ℂ))

def scale (x : ℂˣ) (i : Fin 2) : ℂ := if i = 0 then x.val else x.val⁻¹

def diag (x : ℂˣ) : SL :=
  ⟨Matrix.diagonal (scale x), by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    simp [scale]⟩

def torus (z : Parameters) : Group3 := (diag z.1,diag z.2.1,diag z.2.2)

abbrev stdBasis := Pi.basisFun ℂ (Fin 2)

theorem std_action (x : ℂˣ) (i : Fin 2) :
    standard (diag x) (stdBasis i) = scale x i • stdBasis i := by
  change Matrix.mulVec (Matrix.diagonal (scale x)) _ = _
  funext j
  simp [stdBasis, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.diagonal_apply]
  split <;> simp_all

section
variable {G X Y I J : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] {g : G}
  {ρ : Representation ℂ G X} {τ : Representation ℂ G Y}
  {b : Module.Basis I ℂ X} {c : Module.Basis J ℂ Y} {a : I → ℂ} {d : J → ℂ}

theorem tensor_action (hb : ∀ i, ρ g (b i) = a i • b i) (hc : ∀ i, τ g (c i) = d i • c i)
    (p : I × J) :
    (ρ.tprod τ) g ((b.tensorProduct c) p) =
      (a p.1 * d p.2) • (b.tensorProduct c) p := by
  rcases p with ⟨i,j⟩
  rw [Module.Basis.tensorProduct_apply, Representation.tprod_apply, TensorProduct.map_tmul,
    hb, hc, TensorProduct.smul_tmul_smul]

theorem prod_action (hb : ∀ i, ρ g (b i) = a i • b i) (hc : ∀ i, τ g (c i) = d i • c i)
    (p : I ⊕ J) :
    (ρ.prod τ) g (b.prod c p) = Sum.elim a d p • b.prod c p := by
  change ((ρ g) (b.prod c p).1, (τ g) (b.prod c p).2) = _
  cases p <;> apply Prod.ext <;> simp [hb,hc]

end

def unitWeight (x : ℂˣ) (s : Sym (Fin 2) 2) := ((s : Multiset _).map (scale x)).prod

def cubeWeight (z : Parameters) (p : Fin 2 × Fin 2 × Fin 2) :=
  scale z.1 p.1 * (scale z.2.1 p.2.1 * scale z.2.2 p.2.2)

def exteriorWeight (z : Parameters) : Sym (Fin 2) 2 ⊕ Sym (Fin 2) 2 ⊕ Unit → ℂ :=
  Sum.elim (unitWeight z.1) (Sum.elim (unitWeight z.2.1) fun _ => 1)

/-- Character of Sym(U ⊗ V ⊗ W) ⊗ Λ(Sym² U ⊕ Sym² V ⊕ ℂ) on the diagonal subgroup. -/
theorem trace_product (z : Parameters) :
    series symGenerators extGenerators (torus z) =
      (∏ p, mk fun n => cubeWeight z p ^ n) *
      ∏ q, (1 + C (exteriorWeight z q) * X) := by
  have hU : ∀ i, U (torus z) (stdBasis i) = scale z.1 i • stdBasis i := std_action z.1
  have hV : ∀ i, V (torus z) (stdBasis i) = scale z.2.1 i • stdBasis i := std_action z.2.1
  have hW : ∀ i, W (torus z) (stdBasis i) = scale z.2.2 i • stdBasis i := std_action z.2.2
  let b := stdBasis.symmetricPower 2
  let c := Module.Basis.singleton Unit ℂ
  have h₁ : ∀ i, U.symmetricPower 2 (torus z) (b i) = unitWeight z.1 i • b i :=
    stdBasis.map_symmetricPower_of_apply _ _ hU
  have h₂ : ∀ i, V.symmetricPower 2 (torus z) (b i) = unitWeight z.2.1 i • b i :=
    stdBasis.map_symmetricPower_of_apply _ _ hV
  have h₃ : ∀ i, Representation.trivial ℂ Group3 ℂ (torus z) (c i) = (1 : ℂ) • c i := by
    intro i
    rw [one_smul]
    rfl
  have hu := tensor_action (b := stdBasis) (c := stdBasis) (a := scale z.2.1)
    (d := scale z.2.2) (ρ := V) (τ := W) (g := torus z) hV hW
  have hv := tensor_action (b := stdBasis) (a := scale z.1) (ρ := U) (g := torus z)
    (d := fun p : Fin 2 × Fin 2 => scale z.2.1 p.1 * scale z.2.2 p.2) hU hu
  have he := prod_action (b := b) (c := c) (a := unitWeight z.2.1)
    (d := fun _ => 1) (ρ := V.symmetricPower 2) (τ := Representation.trivial ℂ Group3 ℂ)
    (g := torus z) h₂ h₃
  have hf := prod_action (b := b) (a := unitWeight z.1) (ρ := U.symmetricPower 2)
    (g := torus z) h₁ he
  exact diagonal_series symGenerators extGenerators
    (stdBasis.tensorProduct (stdBasis.tensorProduct stdBasis))
    (b.prod (b.prod c)) (cubeWeight z) (exteriorWeight z)
    hv hf

end HookLean.Young.Torus
