import HookMathlib.HookTriangle
import HookMathlib.HookFormula

/-!
# Recovering the multiplicity of three hooks from adjacent values

The sum of two consecutive hook characters is the signed subset
character with the larger leg. The same adjacent sums on the candidate
triangle indicator count exactly the three singleton choices. Undo
them one coordinate at a time, starting at leg zero.
-/

noncomputable section
namespace HookLean.Young.TripleHook
open Equiv Hooks

variable {n a b c : ℕ}

def adj (F : ℕ → ℤ) (a : ℕ) : ℤ :=
  ∑ i : Fin 2, if i.val ≤ a then F (a-i.val) else 0

theorem adj_zero (F : ℕ → ℤ) : adj F 0 = F 0 := by simp [adj]

theorem adj_step (F : ℕ → ℤ) (i : ℕ) : adj F (i+1) = F (i+1) + F i := by
  simp [adj, Fin.sum_univ_two]

theorem adj_cancel {F G : ℕ → ℤ} (h : ∀ i ≤ a, adj F i = adj G i) : F a = G a := by
  induction a with
  | zero => simpa only [adj_zero] using h 0 le_rfl
  | succ a ih =>
    have hs := h (a+1) le_rfl
    rw [adj_step, adj_step, ih (fun i hi => h i (by omega))] at hs
    exact add_right_cancel hs

def adj3 (F : ℕ → ℕ → ℕ → ℤ) (a b c : ℕ) : ℤ :=
  adj (fun i => adj (fun j => adj (F i j) c) b) a

theorem adj3_cancel {F G : ℕ → ℕ → ℕ → ℤ}
    (h : ∀ i ≤ a, ∀ j ≤ b, ∀ k ≤ c, adj3 F i j k = adj3 G i j k) :
    F a b c = G a b c :=
  adj_cancel fun k hk =>
    adj_cancel (F := fun j => adj (F a j) k) (G := fun j => adj (G a j) k) fun j hj =>
      adj_cancel (F := fun i => adj (fun l => adj (F i l) k) j)
        (G := fun i => adj (fun l => adj (G i l) k) j) fun i hi => h i hi j hj k hk

def candidate (n a b c : ℕ) : ℤ := if Triangle a b c then n.factorial else 0

theorem adj3_candidate (hs : a+b+c+2 ≤ 2*n) :
    adj3 (candidate n) a b c = (n.factorial : ℤ) *
      count n id id id (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) := by
  classical
  have he : count n id id id (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) =
      Fintype.card {p : Bits // Fits a b c p} := by
    unfold count
    refine @Fintype.card_congr _ _ ?_ ?_ (bitsEquiv hs)
  rw [he, Fintype.card_subtype, ← Finset.sum_boole]
  unfold adj3 adj
  simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  by_cases hi : i.val ≤ a <;> by_cases hj : j.val ≤ b <;> by_cases hk : k.val ≤ c <;>
    simp [Fits, candidate, hi, hj, hk]

def signed (n i : ℕ) (g : Perm (Fin n)) := youngChar id (sliceSizes n i) g

def inner (n a b c : ℕ) := ∑ g : Perm (Fin n), hookTrace n a g * hookTrace n b g * hookTrace n c g

theorem adj_signed (hi : a < n) (F : Perm (Fin n) → ℤ → ℤ)
    (hF : ∀ g x y, F g (x+y) = F g x + F g y) :
    adj (fun i => ∑ g, F g (hookTrace n i g)) a = ∑ g, F g (signed n a g) := by
  cases a with
  | zero => simp only [adj_zero, signed, youngChar_slice_zero hi]
  | succ i =>
    simp only [adj_step, signed, youngChar_slice_step (show i < n by omega), hF, Finset.sum_add_distrib]

theorem adj3_inner (ha : a < n) (hb : b < n) (hc : c < n) :
    adj3 (inner n) a b c = ∑ g, signed n a g * signed n b g * signed n c g := by
  have h₃ (i j : ℕ) : adj (inner n i j) c =
      ∑ g, hookTrace n i g * hookTrace n j g * signed n c g :=
    adj_signed hc (fun g z => hookTrace n i g * hookTrace n j g * z)
      (fun _ _ _ => mul_add ..)
  have h₂ (i : ℕ) : adj (fun j => adj (inner n i j) c) b =
      ∑ g, hookTrace n i g * signed n b g * signed n c g := by
    simp_rw [h₃]
    exact adj_signed hb (fun g y => hookTrace n i g * y * signed n c g)
      (fun _ _ _ => by rw [mul_add,add_mul])
  unfold adj3
  simp_rw [h₂]
  exact adj_signed ha (fun g x => x * signed n b g * signed n c g)
    (fun _ _ _ => by rw [add_mul,add_mul])

theorem inner_eq (ha : a < n) (hb : b < n) (hc : c < n) (hs : a+b+c+2 ≤ 2*n) :
    inner n a b c = candidate n a b c := by
  apply adj3_cancel
  intro i hi j hj k hk
  have ht : ∑ x, sliceSizes n i x = n := by
    simp only [sliceSizes, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    omega
  rw [adj3_candidate (by omega), adj3_inner (by omega) (by omega) (by omega)]
  exact signed_orbit_count _ _ _ _ _ _ _ ht

end HookLean.Young.TripleHook
