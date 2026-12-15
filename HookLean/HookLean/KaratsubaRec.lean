import HookLean.KaratsubaCombine

/-!
# A recursive subquadratic multiplier

Use widths w(d) = 2^d + 2. At every positive level the width is
even and half the width plus one is exactly w(d-1). All three calls
therefore use the same smaller width. Adding a linear term to the
cost gives a bound that triples at each level.
-/

namespace HookLean.BinaryWord.Karatsuba

def width (d : Nat) := 2^d + 2
def half (d : Nat) := 2^d + 1

theorem width_succ (d : Nat) : width (d+1) = 2*half d := by
  rw [width, half, Nat.pow_succ]
  omega

theorem width_le (d : Nat) : width d ≤ 3*2^d := by
  have := Nat.two_pow_pos d
  unfold width
  omega

/-- The last allowance pays for routing the three calls, setting up
the subproblem widths, and returning the product to the parent. -/
def multiply : Nat → Word → Word → Word × Nat
  | 0, a, b => bottom a b
  | d+1, a, b =>
    let m := half d
    let u := split m a
    let v := split m b
    let p := multiply d u.1.lo v.1.lo
    let q := multiply d u.1.hi v.1.hi
    let r := multiply d u.1.sum v.1.sum
    let z := combine m p.1 q.1 r.1
    (z.1, p.2 + q.2 + r.2 + u.2 + v.2 + z.2 + 132*(m+1))

theorem multiply_spec (d : Nat) {a b : Word} {x y : Nat}
    (hx : Holds a (width d) x) (hy : Holds b (width d) y) :
    Holds (multiply d a b).1 (2*width d) (x*y) ∧
      (multiply d a b).2 + 3000*2^d ≤ 4096*3^d := by
  induction d generalizing a b x y with
  | zero =>
    obtain ⟨hv,hc⟩ := bottom_spec hx hy
    exact ⟨hv,Nat.le_trans (Nat.add_le_add_right hc 3000) (by decide)⟩
  | succ d ih =>
    have hxy := product_lt hx hy
    rw [width_succ] at hx hy
    obtain ⟨u,v,rfl,h₁,h₂,h₃,hu⟩ := split_spec hx
    obtain ⟨w,z,rfl,h₄,h₅,h₆,hv⟩ := split_spec hy
    obtain ⟨hp,cp⟩ := ih h₁ h₄
    obtain ⟨hq,cq⟩ := ih h₂ h₅
    obtain ⟨hr,cr⟩ := ih h₃ h₆
    obtain ⟨he,hc⟩ := combine_spec (m := half d) _ _ _ u v w z hp.value hq.value hr.value
    simp only [multiply]
    constructor
    · rw [he, show 4*half d = 2*width (d+1) by rw [width_succ]; omega]
      exact holds_encode hxy
    · rw [Nat.pow_succ, Nat.pow_succ]
      have hw : half d + 1 ≤ 3*2^d := width_le d
      omega

end HookLean.BinaryWord.Karatsuba
