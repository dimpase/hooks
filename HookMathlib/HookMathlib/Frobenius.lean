import HookMathlib.CharacterRow

/-!
# The weighted power-sum specialization

For a genuine symmetric-group representation, compute the scaled Frobenius
characteristic by its defining sum over group elements. This specification
is independent of the interpolation grid and is not used as an efficient
evaluation algorithm. Pass any evaluator agreeing on the finite grid to
`recover_multiplicity`.
-/

noncomputable section
namespace HookLean.Symmetric

open ClassBound
variable {n : ℕ} {K U V W : Type*} [Field K] [CharZero K]
  [AddCommGroup U] [Module K U] [FiniteDimensional K U]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Product of the cycle lengths, with multiplicity. -/
def powerFactor : Point → Point → Nat
  | w :: ws, a :: as => w^a * powerFactor ws as
  | _, _ => 1

theorem z_split {ws a : Point} (hl : a.length = ws.length) :
    centralizer ws a = powerFactor ws a * multiFact a := by
  induction a generalizing ws with
  | nil => cases ws <;> simp [centralizer, powerFactor, multiFact]
  | cons a as ih =>
    cases ws with
    | nil => simp at hl
    | cons w ws =>
      rw [centralizer, powerFactor, multiFact, ih (by simpa using hl)]
      ac_rfl

theorem scaled_weight {a : Point} (ha : a ∈ Grid.layer n n) :
    classSize n a * powerFactor (weights n) a = fact n / multiFact a := by
  obtain ⟨hl, hw, _⟩ := Grid.mem_layer.mp ha
  have len : a.length = (weights n).length := by simp [hl]
  have zc := classSize_mul_z hl hw
  rw [z, hl, z_split len, ← Nat.mul_assoc] at zc
  exact (Nat.div_eq_of_eq_mul_left (multiFact_pos a) zc.symm).symm

/-- Substitute pᵢ = i·xᵢ for each power sum. -/
def subst (x : Point) := (weights x.length).zipWith (· * ·) x

theorem monomial_scale {ws a x : Point} (h : a.length = ws.length) (l : x.length = a.length) :
    monomial a (ws.zipWith (· * ·) x) =
      (powerFactor ws a : ℤ) * monomial a x := by
  induction a generalizing ws x with
  | nil => cases ws <;> simp [monomial, powerFactor]
  | cons b bs ih =>
    cases ws with
    | nil => simp at h
    | cons w ws =>
      cases x with
      | nil => simp at l
      | cons t xs =>
        simp only [List.zipWith_cons_cons, monomial, powerFactor,
          ih (ws := ws) (x := xs) (by simpa using h) (by simpa using l),
          Int.natCast_mul, Int.natCast_pow, mul_pow]
        ac_rfl

/-- The integer value of χ(g), specified without a partition indexing. -/
def traceInt (ρ : Representation K (Sn n) U) (g : Sn n) : ℤ :=
  (symmetric_integer ρ g).choose

theorem traceInt_eq (ρ : Representation K (Sn n) U) (g : Sn n) :
    traceInt ρ g = characterRow ρ (idx g) :=
  Int.cast_injective (α := K) ((symmetric_integer ρ g).choose_spec.trans (isRow ρ g).symm)

/-- n! ch(ρ) with pᵢ = i·xᵢ. Fixed points contribute x₁. -/
def frobenius (ρ : Representation K (Sn n) U) (x : Point) : ℤ :=
  ∑ g : Sn n, traceInt ρ g * monomial (idx g) (subst x)

/-- Regrouping the defining sum cancels the cycle length powers in z. -/
theorem frobenius_scaled (ρ : Representation K (Sn n) U) {x : Point} (hx : x.length = n) :
    frobenius ρ x = scaled n (characterRow ρ) x := by
  unfold frobenius
  simp only [traceInt_eq, subst, hx]
  have hterm (g : Sn n) : characterRow ρ (idx g) *
      monomial (idx g) (List.zipWith (· * ·) (weights n) x) =
      characterRow ρ (idx g) * (powerFactor (weights n) (idx g) : ℤ) * monomial (idx g) x := by
    have hlen := (Grid.mem_layer.mp (idx_mem g)).1
    rw [monomial_scale (by simp [hlen]) (by rw [hx, hlen]), mul_assoc]
  simp_rw [hterm]
  rw [group_sum n (characterRow ρ) (fun a => (powerFactor (weights n) a : ℤ))
        (fun a => monomial a x)]
  unfold numerator scaled expansion
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  dsimp only
  rw [← scaled_weight ha, Int.natCast_mul]
  ac_rfl

theorem frobenius_samples (ρ : Representation K (Sn n) U) :
    SamplesFor n (frobenius ρ) (characterRow ρ) :=
  fun _ hx => frobenius_scaled ρ (Grid.mem_points.mp hx).1

/-- Exact character extraction from a single finite difference. -/
theorem recover_trace (ρ : Representation K (Sn n) U) (g : Sn n) :
    mixed (idx g) (frobenius ρ) = (fact n : ℤ) * traceInt ρ g := by
  rw [traceInt_eq]
  have m := idx_mem g
  have e := sweep_correct (frobenius_samples ρ) [] (idx g) (by
    simpa using (List.mem_filter.mp m).1)
  have e' := sweep_correct (F := frobenius ρ) (G := frobenius ρ)
    (fun _ _ => rfl) [] (idx g) (by simpa using (List.mem_filter.mp m).1)
  simpa only [List.nil_append, extract_scaled (characterRow ρ) m] using e'.symm.trans e

/-- No precomputed character rows are needed by this algorithm. Its inputs
are evaluators for the three scaled specializations on the grid. -/
theorem recover_multiplicity (ρ : Representation K (Sn n) U) (σ : Representation K (Sn n) V)
    (τ : Representation K (Sn n) W) {F G H : Values}
    (hF : ∀ x ∈ Grid.points n, F x = frobenius ρ x)
    (hG : ∀ x ∈ Grid.points n, G x = frobenius σ x)
    (hH : ∀ x ∈ Grid.points n, H x = frobenius τ x) :
    fromSamples n F G H = (multiplicity ρ σ τ : ℤ) :=
  interpolation_multiplicity (isRow ρ) (isRow σ) (isRow τ)
    (fun x hx => (hF x hx).trans (frobenius_samples ρ x hx))
    (fun x hx => (hG x hx).trans (frobenius_samples σ x hx))
    (fun x hx => (hH x hx).trans (frobenius_samples τ x hx))

theorem frobenius_multiplicity (ρ : Representation K (Sn n) U)
    (σ : Representation K (Sn n) V) (τ : Representation K (Sn n) W) :
    fromSamples n (frobenius ρ) (frobenius σ) (frobenius τ) = (multiplicity ρ σ τ : ℤ) :=
  recover_multiplicity ρ σ τ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

end HookLean.Symmetric
