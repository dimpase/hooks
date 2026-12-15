import HookMathlib.Standard
import HookLean.AllHooks
import HookLean.Paired

/-!
# The 27 ordered triples in S₃

Indices 0, 1, 2 denote the trivial, standard and sign representations,
respectively. The same index is the leg length in the three hook shapes.
The final comparisons use actual dimensions of intertwining spaces.
-/

noncomputable section
namespace HookLean.Symmetric.S3

open Equiv

abbrev Line := Fin 1 → ℚ

/-- The one-dimensional trivial representation. -/
def trivialRep : Representation ℚ (Sn 3) Line := Representation.trivial ℚ (Sn 3) Line

/-- The sign of the permutation acts by a scalar on a rational line. -/
def signRep : Representation ℚ (Sn 3) Line :=
  (algebraMap ℚ (Module.End ℚ Line)).toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp ((Units.coeHom ℤ).comp Perm.sign))

theorem trivial_row : IsRow trivialRep JT.trivial3 := by
  intro g
  change ((1 : ℤ) : ℚ) = LinearMap.trace ℚ Line 1
  simp [Line, LinearMap.trace_one]

theorem sign_character (g : Sn 3) :
    signRep.character g = ((Perm.sign g : ℤ) : ℚ) := by
  change LinearMap.trace ℚ Line
    (algebraMap ℚ (Module.End ℚ Line) ((Perm.sign g : ℤ) : ℚ)) = _
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.trace_one]
  simp [Line]

private def nontrivialCycles (a : Point) :=
  (partsOf (weights 3) a).filter (fun i => 2 ≤ i)

theorem sign_row : IsRow signRep JT.sign3 := by
  intro g
  have h : ∀ a ∈ Grid.layer 3 3, JT.sign3 a =
      (-1 : ℤ) ^ ((nontrivialCycles a).sum + (nontrivialCycles a).card) := by decide
  have c : nontrivialCycles (idx g) = g.cycleType := by
    rw [nontrivialCycles, partsOf_idx, Perm.filter_parts_partition_eq_cycleType]
  rw [h _ (idx_mem g), c, sign_character, Perm.sign_of_cycleType,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

def dim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

abbrev Space (i : Fin 3) := Fin (dim i) → ℚ

def rep : (i : Fin 3) → Representation ℚ (Sn 3) (Space i)
  | 0 => trivialRep
  | 1 => standardRep
  | 2 => signRep

def row : Fin 3 → Values
  | 0 => JT.trivial3
  | 1 => JT.standard3
  | 2 => JT.sign3

def shape : Fin 3 → List ℕ
  | 0 => [3]
  | 1 => [2,1]
  | 2 => [1,1,1]

theorem rows (i : Fin 3) : IsRow (rep i) (row i) := by
  fin_cases i
  · exact trivial_row
  · exact standard_isRow
  · exact sign_row

theorem samples (i : Fin 3) : SamplesFor 3 (jtSample (shape i)) (row i) := by
  fin_cases i
  · exact JT.grid_trivial3
  · exact JT.grid_standard3
  · exact JT.grid_sign3

/-- For all ordered triples of the three shapes, interpolating the
Jacobi–Trudi samples gives the dimension of the intertwiner space. -/
theorem interpolated (i j k : Fin 3) :
    fromSamples 3 (jtSample (shape i)) (jtSample (shape j)) (jtSample (shape k)) =
      (multiplicity (rep i) (rep j) (rep k) : ℤ) :=
  interpolation_multiplicity (rows i) (rows j) (rows k) (samples i) (samples j) (samples k)


/-- The S₃ tensor-product rule, written symmetrically in the three labels.
With no standard factor, the number of sign factors must be even.
One standard factor gives zero. Two or three give one. -/
def expected (i j k : Fin 3) : ℤ :=
  match [i,j,k].count 1 with
  | 0 => if [i,j,k].count 2 % 2 = 0 then 1 else 0
  | 1 => 0
  | _ => 1

set_option maxHeartbeats 2000000 in
theorem interpolation_values : ∀ i j k : Fin 3,
    fromSamples 3 (jtSample (shape i)) (jtSample (shape j)) (jtSample (shape k)) =
      expected i j k := by decide +kernel

theorem dimensions (i j k : Fin 3) :
    (multiplicity (rep i) (rep j) (rep k) : ℤ) = expected i j k :=
  (interpolated i j k).symm.trans (interpolation_values i j k)

set_option maxHeartbeats 4000000 in
theorem paired_values : ∀ i j k : Fin 3,
    Paired.signedFormula (Paired.hook 3 i) (Paired.hook 3 j) (Paired.hook 3 k) 3 =
      expected i j k := by decide +kernel

/-- The signed carry algorithm agrees with the intertwiner dimension
for every triple of partitions of three. -/
theorem paired (i j k : Fin 3) :
    Paired.signedFormula (Paired.hook 3 i) (Paired.hook 3 j) (Paired.hook 3 k) 3 =
      (multiplicity (rep i) (rep j) (rep k) : ℤ) :=
  (paired_values i j k).trans (dimensions i j k).symm



/-- Compute the three tensor multiplicities by a single shared tree. -/
theorem allHooks (i j : Fin 3) :
    Paired.allHooks (Paired.hook 3 i) (Paired.hook 3 j) 3 =
      [(multiplicity (rep i) (rep j) (rep 0) : ℤ),
       (multiplicity (rep i) (rep j) (rep 1) : ℤ),
       (multiplicity (rep i) (rep j) (rep 2) : ℤ)] := by
  have hs : ∀ t : Fin 3, Paired.size (Paired.hook 3 t) = 3 := by decide
  rw [Paired.allHooks_correct _ _ _ (by decide) (hs i) (hs j),
      ← paired i j 0, ← paired i j 1, ← paired i j 2]
  rfl

end HookLean.Symmetric.S3
