import HookMathlib.SquareWeights
import HookMathlib.FlowSeriesSquare

/-!
# Weight multiplicities for the graded SL₂(ℂ)³-module

The Laurent coefficient of Φ₂ is the dimension of the simultaneous
eigenspace for the corresponding weight. The extremal result follows
from the strict comparison of the flow counts.
-/

noncomputable section
namespace HookLean.Young.Torus
open HookLean.Graded Double FlowSeries PowerSeries

theorem split_action (j : ℕ) : Split (V := Total j) torusHom (action j) := by
  have hU : Split torusHom U := ⟨_,stdBasis,fun z i => ⟨_,std_action z.1 i⟩⟩
  have hV : Split torusHom V := ⟨_,stdBasis,fun z i => ⟨_,std_action z.2.1 i⟩⟩
  have hW : Split torusHom W := ⟨_,stdBasis,fun z i => ⟨_,std_action z.2.2 i⟩⟩
  have h₀ : Split torusHom (Representation.trivial ℂ Group3 ℂ) :=
    ⟨_,Module.Basis.singleton Unit ℂ,fun _ _ => ⟨1,(one_smul ℂ _).symm⟩⟩
  exact (hU.tensor (hV.tensor hW)).piece
    ((hU.symmetric 2).prod ((hV.symmetric 2).prod h₀)) j

/-- The actual joint eigenspace in total degree j. -/
def joint (j : ℕ) (p q s : ℤ) : Submodule ℂ (Total j) :=
  weightSpace (V := Total j) (action j) torusHom (weight p q s)

theorem mem_joint {j : ℕ} {p q s : ℤ} {v : Total j} :
    v ∈ joint j p q s ↔ ∀ z : Parameters,
      action j (torus z) v =
        (z.1.val ^ p * (z.2.1.val ^ q * z.2.2.val ^ s)) • v := Iff.rfl

private theorem trace_expansion (j : ℕ) (z : Parameters) :
    Finsupp.linearCombination ℂ (fun ψ : Parameters →* ℂ => (ψ : Parameters → ℂ))
      (weights (coeff j (phi 2))) z =
    Representation.character (V := Total j) (action j) (torusHom z) := by
  rw [expansion, degree_character]
  rfl

theorem joint_rank (j : ℕ) (p q s : ℤ) :
    (Module.finrank ℂ (joint j p q s) : ℂ) =
      weights (coeff j (phi 2)) (weight p q s) := by
  have h := rank_of_trace (V := Total j) (T := Parameters) (G := Group3) (action j)
    torusHom (split_action j) (weights (coeff j (phi 2))) (trace_expansion j) (weight p q s)
  exact h

/-- Coefficient extraction after the change of variables in Section 9.1. -/
theorem weight_coefficient (j : ℕ) {δ : Side 2 → ℤ} (hδ : balanced δ) :
    (Module.finrank ℂ (joint j (coordP δ) (coordQ δ) (coordS δ)) : ℤ) =
      FlowSeries.extract j δ (phi 2) := by
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast, joint_rank]
  exact weights_apply j hδ

theorem weight_flows (j : ℕ) {δ : Side 2 → ℤ} (hδ : balanced δ) :
    Module.finrank ℂ (joint j (coordP δ) (coordQ δ) (coordS δ)) = Nat.card (Flow 2 j δ) := by
  simpa only [extract_phi, Nat.cast_inj] using weight_coefficient j hδ

/-- The inverse of the change of coordinates on the common-parity lattice. -/
def divergence (p q s : ℤ) : Side 2 → ℤ :=
  Square.vertex ((s+p)/2) ((-s-q)/2) ((s-p)/2) ((q-s)/2)

theorem divergence_spec {p q s : ℤ} (hp : p % 2 = s % 2) (hq : q % 2 = s % 2) :
    balanced (divergence p q s) ∧ coordP (divergence p q s) = p ∧
      coordQ (divergence p q s) = q ∧ coordS (divergence p q s) = s := by
  simp [divergence, balanced, coordP, coordQ, coordS]
  omega

theorem weight_parity (j : ℕ) (p q s : ℤ) (h : Module.finrank ℂ (joint j p q s) ≠ 0) :
    p % 2 = s % 2 ∧ q % 2 = s % 2 := by
  classical
  have hn : weights (coeff j (phi 2)) (weight p q s) ≠ 0 := by
    rw [← joint_rank]
    exact Nat.cast_ne_zero.mpr h
  by_contra hp
  apply hn
  rw [weights, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun δ hδ => Finsupp.single_eq_of_ne fun he => ?_
  obtain ⟨rfl,rfl,rfl⟩ := weight_injective he
  have hb := support_balanced hδ
  unfold balanced at hb
  unfold coordP coordQ coordS at hp
  omega

theorem central_rank (j : ℕ) :
    Module.finrank ℂ (joint j 0 0 0) = Extremal.Q j :=
  (weight_flows j (δ := 0) (by unfold balanced; decide)).trans (zero_flow_card j)

/-- The odd central weight dominates the other odd weights. -/
theorem odd_rank (j : ℕ) {p q s : ℤ} (hp : p % 2 = 1) (hq : q % 2 = 1) (hs : s % 2 = 1) :
    Module.finrank ℂ (joint j p q s) ≤ Module.finrank ℂ (joint j 1 1 1) := by
  obtain ⟨hb,ha,hd,hc⟩ := divergence_spec (hp.trans hs.symm) (hq.trans hs.symm)
  have e := (weight_flows j hb).trans (Nat.card_congr (cubeEquiv j hb))
  rw [ha,hd,hc] at e
  have h₁ : balanced (squareDelta 1) := by unfold balanced; decide
  have e₁ := (weight_flows j h₁).trans (Nat.card_congr (cubeEquiv j h₁))
  exact e.trans_le ((Cube.odd_le hp hq hs).trans_eq e₁.symm)

/-- Strict maximum in every homogeneous degree, over all integer weights. -/
theorem rank_strict (j : ℕ) {p q s : ℤ} (h : p ≠ 0 ∨ q ≠ 0 ∨ s ≠ 0) :
    Module.finrank ℂ (joint j p q s) < Module.finrank ℂ (joint j 0 0 0) := by
  rw [central_rank]
  by_cases hz : Module.finrank ℂ (joint j p q s) = 0
  · exact hz.trans_lt ((Nat.zero_le _).trans_lt (unit_flow_lt j))
  obtain ⟨hp,hq⟩ := weight_parity j p q s hz
  obtain ⟨hb,ha,hd,hc⟩ := divergence_spec hp hq
  have he : divergence p q s ≠ 0 := by
    intro hh
    rw [hh] at ha hd hc
    simp [coordP,coordQ,coordS] at ha hd hc
    omega
  have e := weight_flows j hb
  rw [ha,hd,hc] at e
  exact e.trans_lt (strict_flow_card j _ he)

/-- The quartic is attained at exactly one weight. -/
theorem rank_max_iff (j : ℕ) (p q s : ℤ) :
    Module.finrank ℂ (joint j p q s) = Extremal.Q j ↔ p = 0 ∧ q = 0 ∧ s = 0 := by
  constructor
  · intro he
    by_contra! h
    have hn : p ≠ 0 ∨ q ≠ 0 ∨ s ≠ 0 := by tauto
    have hl := rank_strict j hn
    rw [central_rank, he] at hl
    exact lt_irrefl _ hl
  · rintro ⟨rfl,rfl,rfl⟩
    exact central_rank j

end HookLean.Young.Torus
