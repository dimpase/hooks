import HookMathlib.SquareModule
import HookMathlib.DoubleBridge
import HookMathlib.FlowSeriesCount
import Mathlib.Algebra.MonoidAlgebra.Lift

/-!
# Specializing the Laurent variables to the three weight coordinates

An edge contributes its outgoing weight minus its incoming weight. Cross
edges have the eight independent sign triples. The internal nonloop
edges give the four weights with a single nonzero entry of absolute value
two. The remaining three loops have zero weight.
-/

noncomputable section
namespace HookLean.Young.Torus
open Double FlowSeries PowerSeries Finset

/-- The three weight coordinates evaluated on a diagonal element. -/
def monomial (z : Parameters) (δ : Side 2 → ℤ) : ℂ :=
  z.1.val ^ coordP δ * (z.2.1.val ^ coordQ δ * z.2.2.val ^ coordS δ)

def monomialHom (z : Parameters) : Multiplicative (Side 2 → ℤ) →* ℂ where
  toFun δ := monomial z δ.toAdd
  map_one' := by simp [monomial, coordP, coordQ, coordS]
  map_mul' δ ε := by
    have h₁ (a b : Side 2 → ℤ) : coordP (a + b) = coordP a + coordP b := by
      simp only [coordP, Pi.add_apply]; omega
    have h₂ (a b : Side 2 → ℤ) : coordQ (a + b) = coordQ a + coordQ b := by
      simp only [coordQ, Pi.add_apply]; omega
    have h₃ (a b : Side 2 → ℤ) : coordS (a + b) = coordS a + coordS b := by
      simp only [coordS, Pi.add_apply]; omega
    change monomial z (δ.toAdd + ε.toAdd) = _
    simp only [monomial, h₁, h₂, h₃, zpow_add₀ z.1.ne_zero,
      zpow_add₀ z.2.1.ne_zero, zpow_add₀ z.2.2.ne_zero]
    ac_rfl

def evaluate (z : Parameters) : Laurent 2 →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (Int.castRingHom ℂ) (monomialHom z)
    fun _ _ => Commute.all _ _

theorem evaluate_single (z : Parameters) (δ : Side 2 → ℤ) (a : ℤ) :
    evaluate z (AddMonoidAlgebra.single δ a) = a * monomial z δ := by
  rw [evaluate, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

def cross (p : Fin 2 × Fin 2 × Fin 2) : Edge 2 :=
  if p.2.2 = 0 then ((false,p.1),(true,p.2.1.rev))
  else ((true,p.2.1),(false,p.1.rev))

theorem cross_inj : Function.Injective cross := by
  intro p q
  exact (show ∀ p q, cross p = cross q → p = q by decide) p q

theorem cross_image :
    (univ.filter fun e : Edge 2 => e.1.1 ≠ e.2.1) = univ.image cross := by decide

theorem evaluate_cross (z : Parameters) (p : Fin 2 × Fin 2 × Fin 2) :
    evaluate z (ratio (cross p)) = cubeWeight z p := by
  rw [ratio, evaluate_single, Int.cast_one, one_mul]
  rcases p with ⟨i,j,k⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [cross, monomial, coordP, coordQ, coordS, direction, cubeWeight, scale,
      Square.A, Square.B, Square.C, Square.D, Fin.rev]

theorem geometric_product (z : Parameters) :
    PowerSeries.map (evaluate z) (∏ e : Edge 2 with e.1.1 ≠ e.2.1, geometric e) =
      ∏ p, mk fun n => cubeWeight z p ^ n := by
  rw [cross_image, prod_image cross_inj.injOn, map_prod]
  refine prod_congr rfl fun p _ => ?_
  ext n
  rw [coeff_map, coeff_geometric, map_pow, evaluate_cross, coeff_mk]

/-- One symmetric square has eigenvalues x⁻², 1 and x². -/
theorem square_product (x : ℂˣ) :
    (∏ s, (1 + C (unitWeight x s) * X)) =
      (1 + C (x.val⁻¹ ^ 2) * X) * (1 + X) * (1 + C (x.val ^ 2) * X) := by
  rw [← Equiv.prod_comp (TauCeti.symFinTwoEquiv 2).symm, Fin.prod_univ_three]
  simp [unitWeight, scale, pow_two]

theorem binary_product (z : Parameters) :
    PowerSeries.map (evaluate z)
        ((1 + X)^(2*2 - 1) *
          (∏ e : Edge 2 with e.1.1 = e.2.1 ∧ e.1 ≠ e.2, (1 + arrow e))) =
      ∏ q, (1 + C (exteriorWeight z q) * X) := by
  have h : (univ.filter fun e : Edge 2 => e.1.1 = e.2.1 ∧ e.1 ≠ e.2) =
      {(Square.A,Square.C), (Square.C,Square.A), (Square.D,Square.B),
        (Square.B,Square.D)} := by decide
  rw [h, prod_insert (by decide), prod_insert (by decide), prod_insert (by decide),
    prod_singleton, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [exteriorWeight, Sum.elim_inl, Sum.elim_inr, square_product,
    Fintype.prod_unique, map_one, arrow, ratio, map_mul, map_pow, map_add,
    map_X, map_C, evaluate_single, Int.cast_one, one_mul]
  norm_num [monomial, coordP, coordQ, coordS, direction, Square.A, Square.B, Square.C,
    Square.D, zpow_neg, pow_two]
  rw [pow_succ, pow_two]
  ac_rfl

/-- Section 9.1. Evaluating Φ₂ at any point of the diagonal torus gives
the trace series of the stated graded representation of SL₂(ℂ)³. -/
theorem graded_character (z : Parameters) :
    PowerSeries.map (evaluate z) (phi 2) =
      HookLean.Graded.series symGenerators extGenerators (torus z) := by
  rw [phi, map_mul, binary_product, geometric_product, mul_comm, trace_product]

abbrev Total (j : ℕ) := HookLean.Graded.Space
  (TensorProduct ℂ Standard (TensorProduct ℂ Standard Standard))
  (SymmetricPower ℂ (Fin 2) Standard × SymmetricPower ℂ (Fin 2) Standard × ℂ) j

abbrev action (j : ℕ) : Representation ℂ Group3 (Total j) :=
  HookLean.Graded.piece symGenerators extGenerators j

/-- The same identity in each homogeneous degree. -/
theorem degree_character (z : Parameters) (j : ℕ) :
    evaluate z (coeff j (phi 2)) =
      Representation.character (V := Total j) (action j) (torus z) := by
  rw [← coeff_map, graded_character, HookLean.Graded.series, coeff_mk]

end HookLean.Young.Torus
