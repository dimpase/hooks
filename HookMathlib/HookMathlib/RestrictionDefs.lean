import HookMathlib.ExpansionMatrix

/-!
# The two extensions of the Durfee square and the corresponding flows

The row indices are `(false,i)` and the column indices are `(true,i)`.
A monomial of the flow product is a matrix of directed edge multiplicities.
A factor `1 + t xᵢ/xₖ` bounds a multiplicity by one. Geometric series impose
no upper bound. Deleting one diagonal gives the exponent `2r-1` on `1+t`.
-/

noncomputable section
namespace HookLean.Young
open YoungDiagram

variable {r a j m n : ℕ}

/-- Indices of the row and column extensions of the Durfee square. -/
abbrev Side (r : ℕ) := Bool × Fin r

def line (D : YoungDiagram) (p : Side r) : ℕ :=
  if p.1 then D.colLen p.2 else D.rowLen p.2

/-- Length beyond the square. -/
def extension (D : YoungDiagram) (p : Side r) : ℕ := line D p - r

/-- A consecutive gap, measured against zero at the end of each list. -/
def gap (D : YoungDiagram) (p : Side r) : ℕ :=
  extension D p - ((if p.1 then D.colLen (p.2.val+1) else D.rowLen (p.2.val+1)) - r)

/-- Both lists of a rank-`r` partition have all gaps at least `a`. -/
structure Separated (r a : ℕ) (μ : Nat.Partition n) : Prop where
  rank : Young.rank μ = r
  gap : ∀ p : Side r, a ≤ Young.gap (ofPartition μ) p

theorem Separated.mono {μ : Nat.Partition n} (hμ : Separated r a μ) (hj : j ≤ a) :
    Separated r j μ := ⟨hμ.rank, fun p => hj.trans (hμ.gap p)⟩

/-- Required divergence vector, the difference of the two extension lists. -/
def delta (r : ℕ) (μ : Nat.Partition n) (ν : Nat.Partition m) (p : Side r) : ℤ :=
  (extension (ofPartition μ) p : ℤ) - extension (ofPartition ν) p

@[simp] theorem delta_self (r : ℕ) (μ : Nat.Partition n) : delta r μ μ = 0 :=
  funext fun _ => sub_self _

def rowSum {I J : Type} [Fintype J] (M : I × J → ℕ) (p : I) : ℕ := ∑ q, M (p,q)
def colSum {I J : Type} [Fintype I] (M : I × J → ℕ) (q : J) : ℕ := ∑ p, M (p,q)

/-- The coefficient constraints before removing the extra diagonal factor. -/
structure IsFlow (j : ℕ) (δ : Side r → ℤ) (M : Side r × Side r → ℕ) : Prop where
  total : ∑ p, rowSum M p = j
  div : ∀ p, (rowSum M p : ℤ) - colSum M p = δ p
  cap : ∀ p q, p.1 = q.1 → M (p,q) ≤ 1

abbrev FullFlow (r j : ℕ) (δ : Side r → ℤ) :=
  {M : Side r × Side r → ℕ // IsFlow j δ M}

/-- Flows counted by the coefficient of `t^j x^δ` in `Φᵣ`. The deleted
diagonal is the one at the first row index. -/
abbrev Flow (r j : ℕ) (δ : Side r → ℤ) :=
  {M : Side r × Side r → ℕ // IsFlow j δ M ∧ ∀ p : Side r, p.1 = false → p.2.val = 0 → M (p,p) = 0}

theorem IsFlow.le_total {δ : Side r → ℤ} {M : Side r × Side r → ℕ} (h : IsFlow j δ M)
    (p : Side r × Side r) : M p ≤ j := by
  rw [← h.total, show ∑ i, rowSum M i = ∑ p, M p from (Fintype.sum_prod_type M).symm]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)

instance (r j : ℕ) (δ : Side r → ℤ) : Finite (FullFlow r j δ) :=
  Finite.of_injective (fun M p => (⟨M.val p, Nat.lt_succ_of_le (M.property.le_total p)⟩ : Fin (j+1)))
    (fun _ _ h => Subtype.ext (funext fun p => congrArg Fin.val (congrFun h p)))

instance (r j : ℕ) (δ : Side r → ℤ) : Finite (Flow r j δ) :=
  Finite.of_injective (fun M => (⟨M.val, M.property.1⟩ : FullFlow r j δ))
    (fun _ _ h => Subtype.ext (congrArg (fun F : FullFlow r j δ => F.val) h))

end HookLean.Young
