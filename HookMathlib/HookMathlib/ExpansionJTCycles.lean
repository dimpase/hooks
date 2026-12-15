import HookMathlib.ExpansionJTNewton
import HookMathlib.Frobenius
import HookMathlib.YoungCharacter

/-!
# Specializing the cycle monomials

The product over the parts of a permutation is transformed by `weightedEval`
into precisely the integer monomial used in the interpolation grid. Fixed
points supply the parts of size one.
-/

noncomputable section
namespace HookLean.JT

open TauCeti TauCeti.SymmetricFunction Young HookLean.Symmetric

variable {n : ℕ} (R : Type*) [CommRing R]

/-- The power-sum factor of an individual cycle. The value at zero is
irrelevant, since all parts of the cycle partition are positive. -/
def cyclePsum (m : ℕ) : SymmetricFunction R :=
  if hm : m = 0 then 0 else DirectSum.of _ m (stablePsum R hm)

theorem specialization_cycleProduct (d : ℕ) (g : Sn n) :
    specialization R d (cycleProduct (cyclePsum R) g) =
      cycleProduct (MvPolynomial.psum (Fin d) R) g := by
  unfold cycleProduct
  rw [map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun m hm => ?_
  rw [Function.comp_apply, cyclePsum, dite_eq_right (g.partition.parts_pos hm).ne',
    specialization_of, coe_stableSymmetricProj_stablePsum]

private theorem monomial_parts (a w : Point) (ha : a.length = w.length) (p : ℕ → ℕ) :
    (monomial a (w.map p) : R) = ((partsOf w a).map fun m => (p m : R)).prod := by
  induction w generalizing a with
  | nil =>
    have : a = [] := List.length_eq_zero_iff.mp ha
    simp [this, partsOf, monomial]
  | cons b w ih =>
    cases a with
    | nil => simp at ha
    | cons c a =>
      simp only [List.length_cons, Nat.succ.injEq] at ha
      simp only [List.map_cons, monomial, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
        ih a ha, partsOf, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate]

private theorem subst_eq_map (x : Point) (hx : x.length = n) :
    Symmetric.subst x = (weights n).map (fun m => m * x.getD (m-1) 0) := by
  rw [Symmetric.subst, hx]
  apply List.ext_getElem
  · simp [hx]
  · intro i hi hi'
    have hi'' : i < x.length := by simpa [hx] using hi
    simp [weights, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'']

variable [Algebra ℚ R]

/-- The integer monomial in `Symmetric.frobenius` agrees with the substituted
product of power sums. -/
theorem weightedEval_cycleProduct (x : Point) (hx : x.length = n) (g : Sn n) :
    weightedEval R x (cycleProduct (cyclePsum R) g) =
      (monomial (idx g) (Symmetric.subst x) : R) := by
  have hlen : (idx g).length = (weights n).length := by simp [idx]
  rw [subst_eq_map x hx, monomial_parts R _ _ hlen, partsOf_idx]
  unfold cycleProduct
  rw [map_multiset_prod, Multiset.map_map]
  apply congrArg Multiset.prod
  refine Multiset.map_congr rfl fun m hm => ?_
  rw [Function.comp_apply, cyclePsum, dite_eq_right (g.partition.parts_pos hm).ne',
    weightedEval_psum, Nat.cast_mul]

end HookLean.JT
