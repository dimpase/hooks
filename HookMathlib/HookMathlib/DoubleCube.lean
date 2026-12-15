import HookMathlib.DoubleChains
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The eight cube weights and the three binary groups

The unrestricted entries have the eight sign triples as weights. Group
them into four opposite choices of the first sign. The binary groups
use `(2,0,-2)` in a single coordinate each. Pick zero or three bits and
the weight is fixed at zero. Pick one or two and the weights form a
chain of length two. We allow a bound for each group so that swapping
coordinates also swaps the corresponding bounds.
-/

namespace HookLean.Young.Double

@[ext] structure Track where
  degree : ℕ
  segment : Segment

def Track.Valid (t : Track) (l : ℕ) : Prop :=
  t.degree ≤ l ∧ t.segment.size = if t.degree = 1 ∨ t.degree = 2 then 2 else 0

@[ext] structure Cube where
  a : Segment
  b : Segment
  c : Segment
  d : Segment
  x : Track
  y : Track
  z : Track
  loop : ℕ

namespace Cube

/-- Order the four pairs by the other signs `++`, `--`, `+-`, `-+`. -/
def P (u : Cube) : ℤ :=
  u.a.weight + u.b.weight + u.c.weight + u.d.weight + u.x.segment.weight

def Q (u : Cube) : ℤ :=
  (u.a.size : ℤ) - u.b.size + u.c.size - u.d.size + u.y.segment.weight

def S (u : Cube) : ℤ :=
  (u.a.size : ℤ) - u.b.size - u.c.size + u.d.size + u.z.segment.weight

def degree (u : Cube) : ℕ :=
  u.a.size + u.b.size + u.c.size + u.d.size + u.x.degree + u.y.degree + u.z.degree + u.loop

structure Good (j l m n : ℕ) (u : Cube) : Prop where
  total : u.degree = j
  xvalid : u.x.Valid l
  yvalid : u.y.Valid m
  zvalid : u.z.Valid n
  bit : u.loop ≤ 1

structure At (j l m n : ℕ) (p q s : ℤ) (u : Cube) : Prop extends Good j l m n u where
  first : u.P = p
  second : u.Q = q
  third : u.S = s

abbrev Space (j l m n : ℕ) (p q s : ℤ) := {u : Cube // At j l m n p q s u}

variable {j l m n : ℕ} {p q s : ℤ}

private def encodeSegment (j : ℕ) (x : Segment) (h : x.size ≤ j+2) : Fin (j+3) × Fin (j+3) :=
  (⟨x.pos, by unfold Segment.size at h; omega⟩, ⟨x.neg, by unfold Segment.size at h; omega⟩)

private def encodeTrack (j : ℕ) (x : Track) {l : ℕ} (hv : x.Valid l) :
    Fin (l+1) × Fin (j+3) × Fin (j+3) :=
  (⟨x.degree, Nat.lt_succ_of_le hv.1⟩, encodeSegment j x.segment (by rw [hv.2]; split <;> omega))

private def encode (u : Space j l m n p q s) :=
  let h := u.property.total
  (encodeSegment j u.val.a (by unfold degree at h; omega),
   encodeSegment j u.val.b (by unfold degree at h; omega),
   encodeSegment j u.val.c (by unfold degree at h; omega),
   encodeSegment j u.val.d (by unfold degree at h; omega),
   encodeTrack j u.val.x u.property.xvalid, encodeTrack j u.val.y u.property.yvalid,
   encodeTrack j u.val.z u.property.zvalid, (⟨u.val.loop, Nat.lt_succ_of_le u.property.bit⟩ : Fin 2))

instance (j l m n : ℕ) (p q s : ℤ) : Finite (Space j l m n p q s) := by
  refine Finite.of_injective encode ?_
  intro u v h
  simp only [encode, encodeSegment, encodeTrack, Prod.mk.injEq, Fin.mk.injEq] at h
  exact Subtype.ext (by ext <;> tauto)

def swapPQ (u : Cube) : Cube :=
  ⟨⟨u.a.pos,u.d.pos⟩,⟨u.c.neg,u.b.neg⟩,⟨u.c.pos,u.b.pos⟩,⟨u.a.neg,u.d.neg⟩,
    u.y,u.x,u.z,u.loop⟩

def swapPS (u : Cube) : Cube :=
  ⟨⟨u.a.pos,u.c.pos⟩,⟨u.d.neg,u.b.neg⟩,⟨u.a.neg,u.c.neg⟩,⟨u.d.pos,u.b.pos⟩,
    u.z,u.y,u.x,u.loop⟩

private theorem swapPQ_at {u : Cube} (h : At j l m n p q s u) :
    At j m l n q p s u.swapPQ := by
  refine ⟨⟨?_,h.yvalid,h.xvalid,h.zvalid,h.bit⟩,?_,?_,?_⟩
  · rw [← h.total]; simp only [swapPQ, degree, Segment.size]; omega
  · rw [← h.second]; simp only [swapPQ, P, Q, Segment.size, Segment.weight]; omega
  · rw [← h.first]; simp only [swapPQ, P, Q, Segment.size, Segment.weight]; omega
  · rw [← h.third]; simp only [swapPQ, S, Segment.size]; omega

private theorem swapPS_at {u : Cube} (h : At j l m n p q s u) :
    At j n m l s q p u.swapPS := by
  refine ⟨⟨?_,h.zvalid,h.yvalid,h.xvalid,h.bit⟩,?_,?_,?_⟩
  · rw [← h.total]; simp only [swapPS, degree, Segment.size]; omega
  · rw [← h.third]; simp only [swapPS, P, S, Segment.size, Segment.weight]; omega
  · rw [← h.second]; simp only [swapPS, Q, Segment.size]; omega
  · rw [← h.first]; simp only [swapPS, S, P, Segment.size, Segment.weight]; omega

def equivPQ : Space j l m n p q s ≃ Space j m l n q p s where
  toFun u := ⟨u.val.swapPQ, swapPQ_at u.property⟩
  invFun u := ⟨u.val.swapPQ, swapPQ_at u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def equivPS : Space j l m n p q s ≃ Space j n m l s q p where
  toFun u := ⟨u.val.swapPS, swapPS_at u.property⟩
  invFun u := ⟨u.val.swapPS, swapPS_at u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cube
end HookLean.Young.Double
