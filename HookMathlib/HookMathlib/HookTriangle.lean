import HookMathlib.Orbit
import HookMathlib.MatrixDefs

/-!
# Signed intersections of three subsets

The four odd cells have capacity one. Choose the three singleton
cells first. The pair-only cells and the triple cell are then unique
if the three residual sizes satisfy the triangle inequalities, and
impossible otherwise. For total size at most 2(n-1), the outside
cell is nonnegative for every such choice.
-/

noncomputable section
namespace HookLean.Young

def Triangle (a b c : ℕ) := a ≤ b+c ∧ b ≤ c+a ∧ c ≤ a+b

instance (a b c : ℕ) : Decidable (Triangle a b c) := by unfold Triangle; infer_instance

namespace TripleHook
open Hooks
variable {n a b c : ℕ}

theorem triangle_iff :
    Triangle a b c ↔ ∃ x y z t : ℕ, t ≤ 1 ∧
      a = x+y+t ∧ b = x+z+t ∧ c = y+z+t := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨(a+b-c)/2,(a+c-b)/2,(b+c-a)/2,(a+b+c)%2,?_⟩
    omega
  · rintro ⟨x,y,z,t,_,rfl,rfl,rfl⟩
    unfold Triangle
    omega

abbrev Cube (n : ℕ) := Bool × Bool × Bool → Fin (n+1)
abbrev Bits := Fin 2 × Fin 2 × Fin 2
abbrev Arrays (n a b c : ℕ) := {x : Cube n // Admissible id id id
  (sliceSizes n a) (sliceSizes n b) (sliceSizes n c) x}

def Fits (a b c : ℕ) (p : Bits) :=
  p.1.val ≤ a ∧ p.2.1.val ≤ b ∧ p.2.2.val ≤ c ∧
    Triangle (a-p.1.val) (b-p.2.1.val) (c-p.2.2.val)

def singles (x : Arrays n a b c) : Bits :=
  (⟨_,Nat.lt_succ_of_le (x.prop.2.2.2 (true,false,false) rfl)⟩,
   ⟨_,Nat.lt_succ_of_le (x.prop.2.2.2 (false,true,false) rfl)⟩,
   ⟨_,Nat.lt_succ_of_le (x.prop.2.2.2 (false,false,true) rfl)⟩)

theorem fits_singles (x : Arrays n a b c) : Fits a b c (singles x) := by
  have ha := x.prop.1 true
  have hb := x.prop.2.1 true
  have hc := x.prop.2.2.1 true
  simp only [sliceSizes,Fintype.sum_bool,↓reduceIte] at ha hb hc
  simp only [Fits, singles, Triangle]
  omega

theorem singles_injective : Function.Injective (singles (n := n) (a := a) (b := b) (c := c)) := by
  intro x y he
  have ha := (x.prop.1 true).trans (y.prop.1 true).symm
  have hb := (x.prop.2.1 true).trans (y.prop.2.1 true).symm
  have hc := (x.prop.2.2.1 true).trans (y.prop.2.2.1 true).symm
  have hd := (x.prop.1 false).trans (y.prop.1 false).symm
  have hx := x.prop.2.2.2 (true,true,true) rfl
  have hy := y.prop.2.2.2 (true,true,true) rfl
  simp only [Fintype.sum_bool] at ha hb hc hd
  simp only [singles, Prod.mk.injEq, Fin.ext_iff] at he
  apply Subtype.ext
  funext ⟨i,j,k⟩
  apply Fin.ext
  cases i <;> cases j <;> cases k <;> omega

private def fill (p : Bits) (x y z t u : ℕ) : Bool × Bool × Bool → ℕ
  | (true,true,true) => t
  | (true,true,false) => x
  | (true,false,true) => y
  | (false,true,true) => z
  | (true,false,false) => p.1.val
  | (false,true,false) => p.2.1.val
  | (false,false,true) => p.2.2.val
  | (false,false,false) => u

theorem singles_surjective (h : a+b+c+2 ≤ 2*n) (p : Bits) (hp : Fits a b c p) :
    ∃ w : Arrays n a b c, singles w = p := by
  obtain ⟨hi,hj,hk,hs⟩ := hp
  obtain ⟨x,y,z,t,ht,ha,hb,hc⟩ := triangle_iff.mp hs
  let u := n-(x+y+z+t+p.1.val+p.2.1.val+p.2.2.val)
  have hu : x+y+z+t+p.1.val+p.2.1.val+p.2.2.val+u = n := by unfold u; omega
  have hf (q : Bool × Bool × Bool) : fill p x y z t u q < n+1 := by
    obtain ⟨i,j,k⟩ := q
    cases i <;> cases j <;> cases k <;> simp only [fill] <;> omega
  refine ⟨⟨fun q => ⟨_,hf q⟩,?_⟩,rfl⟩
  refine ⟨fun i => ?_,fun j => ?_,fun k => ?_,?_⟩
  · cases i <;> simp only [fill,Fintype.sum_bool,sliceSizes,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases j <;> simp only [fill,Fintype.sum_bool,sliceSizes,Bool.false_eq_true,↓reduceIte] <;> omega
  · cases k <;> simp only [fill,Fintype.sum_bool,sliceSizes,Bool.false_eq_true,↓reduceIte] <;> omega
  · rintro ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;> simp [fill,Paired.marked] <;> omega

def bitsEquiv (h : a+b+c+2 ≤ 2*n) :
    Arrays n a b c ≃ {p : Bits // Fits a b c p} := by
  refine Equiv.ofBijective (fun x => ⟨singles x,fits_singles x⟩)
    ⟨fun _ _ he => singles_injective (congrArg Subtype.val he), ?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨x,hx⟩ := singles_surjective h p hp
  exact ⟨x,Subtype.ext hx⟩

end TripleHook
end HookLean.Young
