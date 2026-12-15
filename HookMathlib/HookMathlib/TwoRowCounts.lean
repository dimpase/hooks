import HookMathlib.Orbit
import HookMathlib.MatrixDefs

/-!
# Triples of subsets with small total size

The unsigned character for block sizes `(n-a,a)` counts fixed `a`-subsets.
For subsets of sizes `a,b,c` with `a+b+c ≤ n` the pair-only and triple
intersections determine the three singleton counts and the outside count.
Taking a difference in each size therefore leaves exactly those four-tuples
for which all three singleton counts vanish.
-/

noncomputable section
namespace HookLean.TwoRow

open Young Hooks Equiv
variable {n : ℕ}

/-- The permutation character on subsets of a fixed size. -/
def subsets (n a : ℕ) (g : Perm (Fin n)) : ℤ :=
  youngChar (fun _ => false) (sliceSizes n a) g

private abbrev Cube (n : ℕ) := Bool × Bool × Bool → Fin (n+1)

private def CubeFits (n a b c : ℕ) (x : Cube n) :=
  Admissible (fun _ => false) (fun _ => false) (fun _ => false)
    (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) x

/-- The regions `AB`, `AC`, `BC` (each excluding the third set) and `ABC`. -/
private abbrev Regions (n : ℕ) :=
  Fin (n+1) × Fin (n+1) × Fin (n+1) × Fin (n+1)

private def first (z : Regions n) : ℕ := z.1.val + z.2.1.val + z.2.2.2.val
private def second (z : Regions n) : ℕ := z.1.val + z.2.2.1.val + z.2.2.2.val
private def third (z : Regions n) : ℕ := z.2.1.val + z.2.2.1.val + z.2.2.2.val

private def Fits (a b c : ℕ) (z : Regions n) :=
  first z ≤ a ∧ second z ≤ b ∧ third z ≤ c

private def regions (x : Cube n) : Regions n :=
  (x (true,true,false), x (true,false,true), x (false,true,true), x (true,true,true))

private theorem bounds {a b c : ℕ} {x : Cube n} (hx : CubeFits n a b c x) :
    Fits a b c (regions x) := by
  have ha := hx.1 true
  have hb := hx.2.1 true
  have hc := hx.2.2.1 true
  simp only [sliceSizes, Fintype.sum_bool, ↓reduceIte] at ha hb hc
  simp only [regions, Fits, first, second, third]
  omega

private theorem regions_injective {a b c : ℕ} {x y : Cube n}
    (hx : CubeFits n a b c x) (hy : CubeFits n a b c y) (he : regions x = regions y) :
    x = y := by
  have ha := (hx.1 true).trans (hy.1 true).symm
  have hb := (hx.2.1 true).trans (hy.2.1 true).symm
  have hc := (hx.2.2.1 true).trans (hy.2.2.1 true).symm
  have h0 := (hx.1 false).trans (hy.1 false).symm
  simp only [Fintype.sum_bool] at ha hb hc h0
  simp only [regions, Prod.mk.injEq, Fin.ext_iff] at he
  funext ⟨i,j,k⟩
  apply Fin.ext
  cases i <;> cases j <;> cases k <;> omega

private def expand (a b c : ℕ) (z : Regions n) : Bool × Bool × Bool → ℕ
  | (true,true,true) => z.2.2.2.val
  | (true,true,false) => z.1.val
  | (true,false,true) => z.2.1.val
  | (false,true,true) => z.2.2.1.val
  | (true,false,false) => a - first z
  | (false,true,false) => b - second z
  | (false,false,true) => c - third z
  | (false,false,false) => n + z.1.val + z.2.1.val + z.2.2.1.val +
      2 * z.2.2.2.val - (a + b + c)

private theorem regions_surjective {a b c : ℕ} (h : a + b + c ≤ n)
    (z : Regions n) (hz : Fits a b c z) : ∃ x : Cube n, CubeFits n a b c x ∧ regions x = z := by
  simp only [Fits, first, second, third] at hz
  have hlt (p : Bool × Bool × Bool) : expand a b c z p < n+1 := by
    rcases p with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;>
      simp only [expand, first, second, third] <;> omega
  let x : Cube n := fun p => ⟨expand a b c z p, hlt p⟩
  refine ⟨x, ?_, rfl⟩
  refine ⟨fun i => ?_, fun j => ?_, fun k => ?_, fun p hp => ?_⟩
  · cases i <;> simp only [Fintype.sum_bool, sliceSizes, Bool.false_eq_true, ↓reduceIte,
      x, expand, first, second, third] <;> omega
  · cases j <;> simp only [Fintype.sum_bool, sliceSizes, Bool.false_eq_true, ↓reduceIte,
      x, expand, first, second, third] <;> omega
  · cases k <;> simp only [Fintype.sum_bool, sliceSizes, Bool.false_eq_true, ↓reduceIte,
      x, expand, first, second, third] <;> omega
  · contradiction

private def regionEquiv (a b c : ℕ) (h : a + b + c ≤ n) :
    {x : Cube n // CubeFits n a b c x} ≃ {z : Regions n // Fits a b c z} := by
  refine Equiv.ofBijective (fun x => ⟨regions x.val, bounds x.property⟩) ⟨?_, ?_⟩
  · intro x y hxy
    exact Subtype.ext (regions_injective x.property y.property (congrArg Subtype.val hxy))
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,he⟩ := regions_surjective h z hz
    exact ⟨⟨x,hx⟩, Subtype.ext he⟩

private def leTest (a x : ℕ) : ℤ := if x ≤ a then 1 else 0

private theorem count_subsets (a b c : ℕ) (h : a + b + c ≤ n) :
    (count n (fun _ => false) (fun _ => false) (fun _ => false)
      (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) : ℤ) =
      ∑ z : Regions n, leTest a (first z) * leTest b (second z) * leTest c (third z) := by
  classical
  have hc : count n (fun _ => false) (fun _ => false) (fun _ => false)
      (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) =
      Fintype.card {z : Regions n // Fits a b c z} := by
    unfold count
    refine @Fintype.card_congr _ _ ?_ ?_ (regionEquiv a b c h)
  rw [hc, Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ha : first z ≤ a <;> by_cases hb : second z ≤ b <;>
    by_cases hc : third z ≤ c <;> simp [Fits, leTest, ha, hb, hc]

private theorem sum_subsets (a b c : ℕ) (h : a + b + c ≤ n) :
    ∑ g, subsets n a g * subsets n b g * subsets n c g =
      (n.factorial : ℤ) * ∑ z : Regions n,
        leTest a (first z) * leTest b (second z) * leTest c (third z) := by
  have hr : ∑ i, sliceSizes n a i = n := by
    simp only [Fintype.sum_bool, sliceSizes, Bool.false_eq_true, ↓reduceIte]
    omega
  unfold subsets
  rw [signed_orbit_count _ _ _ _ _ _ _ hr, count_subsets _ _ _ h]

private def Exact (s : ℕ) (z : Regions n) :=
  first z = s ∧ second z = s ∧ third z = s

/-- Once each set consists solely of multiple intersections, all three
pair-only regions have the same size `q`. The triple region has size `s-2q`. -/
private def exactEquiv (s : ℕ) (hn : s ≤ n) :
    Fin (s/2+1) ≃ {z : Regions n // Exact s z} := by
  let f (q : Fin (s/2+1)) : Regions n :=
    (⟨q, by omega⟩, ⟨q, by omega⟩, ⟨q, by omega⟩, ⟨s - 2*q.val, by omega⟩)
  have hf (q : Fin (s/2+1)) : Exact s (f q) := by
    simp only [Exact, first, second, third, f]
    omega
  refine Equiv.ofBijective (fun q => ⟨f q, hf q⟩) ⟨?_, ?_⟩
  · intro p q h
    exact Fin.ext (congrArg (fun z => z.val.1.val) h)
  · rintro ⟨⟨i,j,k,t⟩, he⟩
    simp only [Exact, first, second, third] at he
    refine ⟨⟨i.val, by omega⟩, Subtype.ext ?_⟩
    change f _ = (i,j,k,t)
    simp only [f, Prod.mk.injEq, Fin.ext_iff, true_and]
    omega

private theorem diff_test {s : ℕ} (hs : 0 < s) (x : ℕ) :
    leTest s x - leTest (s-1) x = if x = s then 1 else 0 := by
  unfold leTest
  split <;> split <;> split <;> omega

private def eqTest (s x : ℕ) : ℤ := if x = s then 1 else 0

private theorem sum_exact (s : ℕ) (hn : s ≤ n) :
    ∑ z : Regions n, eqTest s (first z) * eqTest s (second z) * eqTest s (third z) =
      ((s/2 + 1 : ℕ) : ℤ) := by
  classical
  have h : s/2 + 1 = Fintype.card {z : Regions n // Exact s z} :=
    (Fintype.card_fin _).symm.trans (Fintype.card_congr (exactEquiv s hn))
  rw [h, Fintype.card_subtype, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases ha : first z = s <;> by_cases hb : second z = s <;>
    by_cases hc : third z = s <;> simp [Exact, eqTest, ha, hb, hc]

/-- Taking the three consecutive differences removes the singleton regions. -/
theorem sum_difference (n s : ℕ) (hs : 0 < s) (hn : 3*s ≤ n) :
    ∑ g, (subsets n s g - subsets n (s-1) g) * (subsets n s g - subsets n (s-1) g) *
      (subsets n s g - subsets n (s-1) g) = (n.factorial : ℤ) * ((s/2 + 1 : ℕ) : ℤ) := by
  have hd (x : ℕ) : eqTest s x = leTest s x - leTest (s-1) x := (diff_test hs x).symm
  have h₁ (b c : ℕ) (hb : b ≤ s) (hc : c ≤ s) :
      ∑ g, (subsets n s g - subsets n (s-1) g) * subsets n b g * subsets n c g =
        (n.factorial : ℤ) * ∑ z : Regions n,
          eqTest s (first z) * leTest b (second z) * leTest c (third z) := by
    simp only [hd, sub_mul, Finset.sum_sub_distrib, mul_sub]
    rw [sum_subsets s b c (by omega), sum_subsets (s-1) b c (by omega)]
  have h₂ (c : ℕ) (hc : c ≤ s) :
      ∑ g, (subsets n s g - subsets n (s-1) g) * (subsets n s g - subsets n (s-1) g) *
          subsets n c g =
        (n.factorial : ℤ) * ∑ z : Regions n,
          eqTest s (first z) * eqTest s (second z) * leTest c (third z) := by
    have hd' (z : Regions n) := hd (second z)
    have h := congrArg₂ (· - ·) (h₁ s c (by omega) hc) (h₁ (s-1) c (by omega) hc)
    simpa only [sub_mul, mul_sub, Finset.sum_sub_distrib, hd'] using h
  have hd' (z : Regions n) := hd (third z)
  rw [← sum_exact s (show s ≤ n by omega)]
  have h := congrArg₂ (· - ·) (h₂ s (by omega)) (h₂ (s-1) (by omega))
  simpa only [mul_sub, Finset.sum_sub_distrib, hd'] using h

end HookLean.TwoRow
