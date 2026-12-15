import HookMathlib.ExpansionJTCycles
import HookMathlib.ExpansionJTInput
import HookMathlib.Kronecker
import HookMathlib.Main
import HookMathlib.YoungFrobenius

/-!
# The Jacobi–Trudi calculator computes Specht multiplicities

The specialization of the Frobenius characteristic is the defining group
sum in the interpolation algorithm, after multiplication by the factorial.
For a Specht character the Schur specialization is exactly the integer
Jacobi–Trudi sample on all the required grid points.
-/

noncomputable section
namespace HookLean.JT

open TauCeti TauCeti.SymmetricFunction YoungDiagram Young HookLean.Symmetric

variable {n : ℕ} {U : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The ungrouped Frobenius formula in the full ring of symmetric functions. -/
theorem characteristic_cycle_sum (ρ : Representation ℂ (Sn n) U) :
    ∑ g, (traceInt ρ g : SymmetricFunction ℂ) * cycleProduct (cyclePsum ℂ) g =
      (n.factorial : SymmetricFunction ℂ) * ch n (ClassFunction.ofCharacter ρ) := by
  refine ext_specialization fun d => ?_
  simp only [map_sum, map_mul, map_intCast, map_natCast, specialization_cycleProduct]
  exact cycle_sum_ch d _ (traceInt ρ) fun g => (symmetric_integer ρ g).choose_spec.symm

theorem frobenius_eq_characteristic (ρ : Representation ℂ (Sn n) U) (x : Point)
    (hx : x.length = n) :
    (Symmetric.frobenius ρ x : ℂ) =
      (n.factorial : ℂ) * weightedEval ℂ x (ch n (ClassFunction.ofCharacter ρ)) := by
  have h := congrArg (weightedEval ℂ x) (characteristic_cycle_sum ρ)
  simpa only [Symmetric.frobenius, Int.cast_sum, Int.cast_mul, map_sum, map_mul, map_intCast,
    map_natCast, weightedEval_cycleProduct ℂ x hx] using h

/-- The general Specht–Jacobi–Trudi sample identity. -/
theorem sample_eq_frobenius (μ : Nat.Partition n) (x : Point) (hx : x.length = n) :
    jtSample (ofPartition μ).rowLens x = Symmetric.frobenius (spechtModuleℂ μ).ρ x := by
  apply Int.cast_injective (α := ℂ)
  rw [sample_eq_schur, frobenius_eq_characteristic _ _ hx, ch_specht, fact_eq]

theorem samples_for (μ : Nat.Partition n) :
    SamplesFor n (jtSample (ofPartition μ).rowLens) (characterRow (spechtModuleℂ μ).ρ) :=
  fun x hx => (sample_eq_frobenius μ x (Grid.mem_points.mp hx).1).trans
    (frobenius_samples _ x hx)

/-- Every entry of the executable row is the integer Specht character. -/
theorem row_specht (μ : Nat.Partition n) (g : Sn n) :
    row n (jtSample (ofPartition μ).rowLens) (idx g) = spechtChar μ g := by
  rw [row_correct (samples_for μ) (idx_mem g)]
  apply Int.cast_injective (α := ℂ)
  rw [isRow (spechtModuleℂ μ).ρ g, FDRep.character_ρ, character_spechtModuleℂ_intCast]

/-- The intermediate table in any sweep has the interpolation bit bound. -/
theorem sweep_bits (μ : Nat.Partition n) (i r : ℕ) {x : Point} (hx : x ∈ Grid.points n) :
    ClassBound.bits
      (read (sweep (Grid.points n) (jtSample (ofPartition μ).rowLens) i r) x).natAbs ≤
        n + 4*n*ClassBound.bits n + 1 := by
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  exact interpolation_bits _ (samples_for μ) i r hx

/-- Every prefix of the class sum computed from the three Jacobi–Trudi
rows has the same width bound as the abstract Specht character rows. -/
theorem numerator_bits (μ ν ξ : Nat.Partition n) (hn : 0 < n) (j : ℕ) :
    ClassBound.bits (ClassBound.numerator ((Grid.layer n n).take j) (ClassBound.classSize n)
      (row n (jtSample (ofPartition μ).rowLens)) (row n (jtSample (ofPartition ν).rowLens))
      (row n (jtSample (ofPartition ξ).rowLens))).natAbs ≤ 4*n*ClassBound.bits n := by
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ μ)
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ ν)
  have := FDRep.isIrreducible_of_simple (spechtModuleℂ ξ)
  exact (exact_and_bounded (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ (spechtModuleℂ ξ).ρ hn
    (fun x hx => sample_eq_frobenius μ x (Grid.mem_points.mp hx).1)
    (fun x hx => sample_eq_frobenius ν x (Grid.mem_points.mp hx).1)
    (fun x hx => sample_eq_frobenius ξ x (Grid.mem_points.mp hx).1)).2 j

/-- The interpolation algorithm with its executable Jacobi–Trudi samples
computes the dimension of the Specht intertwiner space. -/
theorem fromSamples_kronecker (μ ν ξ : Nat.Partition n) :
    fromSamples n (jtSample (ofPartition μ).rowLens) (jtSample (ofPartition ν).rowLens)
      (jtSample (ofPartition ξ).rowLens) = (kronecker μ ν ξ : ℤ) :=
  recover_multiplicity (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ (spechtModuleℂ ξ).ρ
    (fun x hx => sample_eq_frobenius μ x (Grid.mem_points.mp hx).1)
    (fun x hx => sample_eq_frobenius ν x (Grid.mem_points.mp hx).1)
    (fun x hx => sample_eq_frobenius ξ x (Grid.mem_points.mp hx).1)

/-- The value printed by `Compute.lean` on three validated lists of rows
with equal sums, from the point where parsing has produced natural numbers. -/
theorem compute (a b c : Point) (ha : validInput a = true) (hb : validInput b = true)
    (hc : validInput c = true) (hab : a.sum = b.sum) (hac : a.sum = c.sum) :
    fromSamples a.sum (jtSample a) (jtSample b) (jtSample c) =
      (kronecker (inputPartition a ha rfl) (inputPartition b hb hab.symm)
        (inputPartition c hc hac.symm) : ℤ) := by
  have h := fromSamples_kronecker (inputPartition a ha rfl) (inputPartition b hb hab.symm)
    (inputPartition c hc hac.symm)
  rwa [input_rows, input_rows, input_rows] at h

end HookLean.JT
