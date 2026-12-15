import HookMathlib.FlowSeries
import HookMathlib.DoubleStrict

/-!
# The two weight series of the square

For rank two, extract the Laurent coefficient of the divergence vector
`(h,0,0,-h)` in each degree. The four side pairs and the two outer tails
are cleared by `(1-t²)⁴(1-t⁴)`. We use the finite recurrence from
`Square` to identify the resulting polynomial.
-/

noncomputable section
namespace HookLean.Young.FlowSeries
open PowerSeries

/-- **Proposition 9.1**, the zero-weight coefficient. -/
theorem extract_zero (j : ℕ) : extract j 0 (phi 2) = Extremal.Q j := by
  rw [extract_phi, zero_flow_card]

/-- **Proposition 9.1**, strictness for every nonzero weight. -/
theorem extract_strict (j : ℕ) (δ : Side 2 → ℤ) (hδ : δ ≠ 0) :
    extract j δ (phi 2) < Extremal.Q j := by
  rw [extract_phi, Nat.cast_lt]
  exact strict_flow_card j δ hδ

theorem extract_max_iff (j : ℕ) (δ : Side 2 → ℤ) :
    extract j δ (phi 2) = Extremal.Q j ↔ δ = 0 := by
  rw [extract_phi, Nat.cast_inj, flow_card_eq_iff]

/-- The one-variable series obtained by fixing a Laurent weight. -/
def F (h : ℤ) : PowerSeries ℚ := mk fun j => (extract j (squareDelta h) (phi 2) : ℚ)

theorem coeff_F (h : ℤ) (j : ℕ) : coeff j (F h) = (extract j (squareDelta h) (phi 2) : ℚ) :=
  coeff_mk ..

private def ofSeq (s : Square.Seq) : PowerSeries ℚ := mk fun j => (s j : ℚ)

private theorem ofSeq_count (h : ℤ) : ofSeq (Square.count (Square.grade h)) = F h := by
  apply PowerSeries.ext
  intro j
  rw [coeff_F, extract_phi, Square.card_flow, ofSeq, coeff_mk]

private theorem ofSeq_diff (s : Square.Seq) (n : ℕ) :
    ofSeq (Square.diff n s) = (1 - X^n) * ofSeq s := by
  apply PowerSeries.ext
  intro j
  simp only [ofSeq, sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_mk,
    Square.diff, Pi.sub_apply, Square.shift]
  split <;> simp

/-- The factor clearing the four side-pair series and the two tails. -/
def denom : PowerSeries ℚ := (1 - X^2)^4 * (1 - X^4)

private theorem ofSeq_clear (s : Square.Seq) :
    ofSeq (Square.clear s) = denom * ofSeq s := by
  simp only [Square.clear, ofSeq_diff, denom]
  ring

private def polynomial : List ℤ → PowerSeries ℚ
  | [] => 0
  | n::ns => C (n : ℚ) + X * polynomial ns

private theorem coeff_polynomial (ns : List ℤ) (j : ℕ) :
    coeff j (polynomial ns) = ((ns[j]?.getD 0 : ℤ) : ℚ) := by
  induction ns generalizing j with
  | nil => simp [polynomial]
  | cons n ns ih =>
    cases j with
    | zero => simp [polynomial]
    | succ j => simp only [polynomial, map_add, coeff_succ_C, coeff_succ_X_mul,
        zero_add, ih, List.getElem?_cons_succ]

private theorem cleared {h : ℤ} (h₀ : 0 ≤ h) (h₁ : h ≤ 1) :
    denom * F h = polynomial ((List.range 21).map (Square.finitePart h)) := by
  rw [← ofSeq_count, ← ofSeq_clear]
  apply PowerSeries.ext
  intro j
  rw [coeff_polynomial, ofSeq, coeff_mk, List.getElem?_map]
  by_cases hj : j < 21
  · rw [Square.finitePart_eq h₀ h₁, List.getElem?_range hj]
    rfl
  · rw [Square.numerator_zero h₀ h₁ j (by omega), List.getElem?_eq_none
      (by simp only [List.length_range]; omega)]
    rfl

private theorem values_zero : (List.range 21).map (Square.finitePart 0) =
    [1,3,5,15,36,52,60,60,35,1,-9,-3,0,0,0,0,0,0,0,0,0] := by decide +kernel

private theorem values_one : (List.range 21).map (Square.finitePart 1) =
    [0,1,5,13,27,47,63,64,48,21,-3,-13,-11,-5,-1,0,0,0,0,0,0] := by decide +kernel

/-- Binary opposite pairs, with differences in the order `-1,0,1`. -/
def pairWeights : Fin 3 → PowerSeries ℚ := ![X, 1 + X^2, X]

/-- The matrix `P₀` in Section 9.2. -/
def P₀ : _root_.Matrix (Fin 3) (Fin 3) (PowerSeries ℚ) :=
  let a : PowerSeries ℚ := X^2 + 2*X^4 - X^6
  let b : PowerSeries ℚ := 2*X^2
  let c : PowerSeries ℚ := 1 + X^4
  !![a,b,a; b,c,b; a,b,a]

/-- The matrix `P₁` in Section 9.2. -/
def P₁ : _root_.Matrix (Fin 3) (Fin 3) (PowerSeries ℚ) :=
  let d : PowerSeries ℚ := 2*X^3 + X^5 - X^7
  let e : PowerSeries ℚ := X^3 + 2*X^5 - X^9
  let f : PowerSeries ℚ := X + X^3
  !![d,d,e; f,f,d; f,f,d]

def numerator (P : _root_.Matrix (Fin 3) (Fin 3) (PowerSeries ℚ)) :=
  (1+X)^3 * dotProduct pairWeights (Matrix.mulVec P pairWeights)

theorem numerator_zero : denom * F 0 = numerator P₀ := by
  rw [cleared (by decide) (by decide), values_zero]
  simp only [polynomial, map_intCast]
  simp [numerator, P₀, Matrix.mulVec, dotProduct, pairWeights, Fin.sum_univ_three]
  ring

theorem numerator_one : denom * F 1 = numerator P₁ := by
  rw [cleared (by decide) (by decide), values_one]
  simp only [polynomial, map_intCast]
  simp [numerator, P₁, Matrix.mulVec, dotProduct, pairWeights, Fin.sum_univ_three]
  ring

end HookLean.Young.FlowSeries
