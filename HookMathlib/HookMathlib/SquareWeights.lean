import HookMathlib.SquareTorus
import HookMathlib.TraceWeights

/-!
# Exponents and the characters of the diagonal subgroup

On the support of Φ₂ the excesses sum to zero. Substitution of the three
weight coordinates therefore keeps distinct characters distinct.
-/

noncomputable section
namespace HookLean.Young.Torus
open Double FlowSeries PowerSeries

def diagHom : ℂˣ →* SL where
  toFun := diag
  map_one' := by
    apply Subtype.ext
    change Matrix.diagonal (scale 1) = 1
    simp
    funext i
    simp [scale]
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.diagonal (scale (x*y)) = Matrix.diagonal (scale x) * Matrix.diagonal (scale y)
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [scale,hi,mul_comm]

def torusHom : Parameters →* Group3 :=
  diagHom.prodMap (diagHom.prodMap diagHom)

/-- The weight character (p,q,s) of the diagonal torus. -/
def weight (p q s : ℤ) : Parameters →* ℂ where
  toFun z := z.1.val ^ p * (z.2.1.val ^ q * z.2.2.val ^ s)
  map_one' := by simp
  map_mul' z w := by
    simp only [Prod.fst_mul, Prod.snd_mul, Units.val_mul, mul_zpow]
    ac_rfl

abbrev excessWeight (δ : Side 2 → ℤ) := weight (coordP δ) (coordQ δ) (coordS δ)

private theorem pow_two_inj {a b : ℤ} (h : (2 : ℂ)^a = 2^b) : a = b := by
  apply (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_zpow, Complex.ofReal_ofNat] using h

theorem weight_injective {p q s p' q' s' : ℤ} (h : weight p q s = weight p' q' s') :
    p = p' ∧ q = q' ∧ s = s' := by
  let u := Units.mk0 (2 : ℂ) (by norm_num)
  exact ⟨pow_two_inj (by simpa [weight,u] using DFunLike.congr_fun h (u,1,1)),
    pow_two_inj (by simpa [weight,u] using DFunLike.congr_fun h (1,u,1)),
    pow_two_inj (by simpa [weight,u] using DFunLike.congr_fun h (1,1,u))⟩

theorem excessWeight_injective {δ ε : Side 2 → ℤ} (hδ : balanced δ) (hε : balanced ε)
    (h : excessWeight δ = excessWeight ε) : δ = ε := by
  obtain ⟨h₁,h₂,h₃⟩ := weight_injective h
  exact coord_injective hδ hε h₁ h₂ h₃

/-- Laurent coefficients collected according to their torus characters. -/
def weights (f : Laurent 2) : (Parameters →* ℂ) →₀ ℂ :=
  ∑ δ ∈ f.coeff.support, Finsupp.single (excessWeight δ) (f.coeff δ : ℂ)

theorem expansion (f : Laurent 2) (z : Parameters) :
    Finsupp.linearCombination ℂ (fun ψ : Parameters →* ℂ => (ψ : Parameters → ℂ))
      (weights f) z = evaluate z f := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [weights, Finsupp.sum, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun δ _ => ?_
  rw [Finsupp.linearCombination_single, Pi.smul_apply, smul_eq_mul, evaluate_single]
  rfl

theorem support_balanced {j : ℕ} {δ : Side 2 → ℤ}
    (h : δ ∈ (coeff j (phi 2)).coeff.support) : balanced δ := by
  have hn : extract j δ (phi 2) ≠ 0 := Finsupp.mem_support_iff.mp h
  rw [extract_phi, Nat.cast_ne_zero] at hn
  by_contra hδ
  have : IsEmpty (Flow 2 j δ) := ⟨fun F => hδ (balanced_of_flow F)⟩
  exact hn (by simp)

theorem weights_apply (j : ℕ) {δ : Side 2 → ℤ} (hδ : balanced δ) :
    weights (coeff j (phi 2)) (excessWeight δ) = (extract j δ (phi 2) : ℂ) := by
  classical
  rw [weights, Finsupp.finsetSum_apply, Finset.sum_eq_single δ]
  · rw [Finsupp.single_eq_same]
    rfl
  · intro ε hε he
    exact Finsupp.single_eq_of_ne (fun h => he (excessWeight_injective (support_balanced hε) hδ h.symm))
  · intro h
    rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp h, Int.cast_zero]

end HookLean.Young.Torus
