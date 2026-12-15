import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int

/-!
# Symmetric chains of a product of integer intervals

A point of an interval of length `m` is represented by two nonnegative
integers summing to `m`. Its weight is their signed difference. When two
intervals are combined, cancel the first positive coordinate against the
second negative one. The amount cancelled labels the chain. Splitting
recovers the original coordinates from the label and a point of that
chain. Iteration gives a reversible move towards the middle, preserving
the lengths of all factors.
-/

namespace HookLean.Young.Double

/-- Same parity, no farther from the middle. -/
def Closer (p q : ℤ) : Prop := p % 2 = q % 2 ∧ q.natAbs ≤ p.natAbs

theorem Closer.zero {p : ℤ} (hp : p % 2 = 0) : Closer p 0 :=
  ⟨hp, Nat.zero_le _⟩

theorem Closer.one {p : ℤ} (hp : p % 2 = 1) : Closer p 1 := by
  refine ⟨hp, ?_⟩
  omega

/-- A signed weight and the two endpoints of its chain, encoded together. -/
@[ext] structure Segment where
  pos : ℕ
  neg : ℕ

namespace Segment

def size (x : Segment) := x.pos + x.neg
def weight (x : Segment) : ℤ := (x.pos : ℤ) - x.neg

theorem ext_size_weight {x y : Segment} (hs : x.size = y.size) (hw : x.weight = y.weight) :
    x = y := by
  unfold size at hs
  unfold weight at hw
  ext <;> omega

theorem abs_le_size (x : Segment) : x.weight.natAbs ≤ x.size := by
  unfold size weight
  omega

/-- Change the weight on a fixed chain. -/
def atWeight (x : Segment) (q : ℤ) : Segment :=
  ⟨((x.size : ℤ) + q).toNat / 2, ((x.size : ℤ) - q).toNat / 2⟩

theorem atWeight_spec (x : Segment) {q : ℤ} (hq : Closer x.weight q) :
    (x.atWeight q).size = x.size ∧ (x.atWeight q).weight = q := by
  have h := hq.2.trans x.abs_le_size
  have he := hq.1
  unfold weight at he
  simp only [atWeight, size, weight] at h ⊢
  omega

def cancel (x y : Segment) := min x.pos y.neg

def join (x y : Segment) : Segment :=
  ⟨x.pos - cancel x y + y.pos, y.neg - cancel x y + x.neg⟩

theorem weight_join (x y : Segment) : (join x y).weight = x.weight + y.weight := by
  simp only [weight, join, cancel]
  omega

/-- Reinsert the cancelled coordinates into a point of the same chain. -/
def split (x y z : Segment) : Segment × Segment :=
  let k := cancel x y
  let a := z.pos - (y.size - k)
  let b := z.pos - a
  (⟨k + a, x.size - (k+a)⟩, ⟨b, y.size - b⟩)

theorem split_join (x y : Segment) : split x y (join x y) = (x,y) := by
  ext <;> simp only [split, size, join, cancel] <;> omega

theorem split_spec (x y z : Segment) (h : z.size = (join x y).size) :
    (split x y z).1.size = x.size ∧ (split x y z).2.size = y.size ∧
    cancel (split x y z).1 (split x y z).2 = cancel x y ∧
    join (split x y z).1 (split x y z).2 = z := by
  simp only [size, join, cancel] at h
  refine ⟨?_,?_,?_,?_⟩
  · simp only [split, size, cancel]; omega
  · simp only [split, size, cancel]; omega
  · simp only [split, size, cancel]; omega
  · ext <;> simp only [split, size, cancel, join] <;> omega

private theorem split_congr {x y a b : Segment} (z : Segment) (h₁ : a.size = x.size)
    (h₂ : b.size = y.size) (h₃ : cancel a b = cancel x y) : split a b z = split x y z := by
  unfold split
  rw [h₁,h₂,h₃]

theorem split_undo (x y z : Segment) (h : z.size = (join x y).size) :
    split (split x y z).1 (split x y z).2 (join x y) = (x,y) := by
  obtain ⟨h₁,h₂,h₃,-⟩ := split_spec x y z h
  calc
    _ = split x y (join x y) := split_congr _ h₁ h₂ h₃
    _ = _ := split_join _ _

end Segment

/-- A nonempty product of chains, with one extra factor at each successor. -/
def Bundle : ℕ → Type
  | 0 => Segment
  | n+1 => Bundle n × Segment

namespace Bundle

def pack : (n : ℕ) → Bundle n → Segment
  | 0, x => x
  | n+1, x => Segment.join (pack n x.1) x.2

def sizes : (n : ℕ) → Bundle n → List ℕ
  | 0, x => [Segment.size x]
  | n+1, x => x.2.size :: sizes n x.1

def replace : (n : ℕ) → Bundle n → Segment → Bundle n
  | 0, _, z => z
  | n+1, x, z =>
    let y := Segment.split (pack n x.1) x.2 z
    (replace n x.1 y.1, y.2)

theorem replace_spec (n : ℕ) (x : Bundle n) (z : Segment) (hz : z.size = (pack n x).size) :
    pack n (replace n x z) = z ∧ sizes n (replace n x z) = sizes n x ∧
    replace n (replace n x z) (pack n x) = x := by
  induction n generalizing z with
  | zero => exact ⟨rfl, congrArg (fun m => [m]) hz, rfl⟩
  | succ n ih =>
    let y := Segment.split (pack n x.1) x.2 z
    obtain ⟨h₁,h₂,-,h₃⟩ := Segment.split_spec (pack n x.1) x.2 z hz
    obtain ⟨h₄,h₅,h₆⟩ := ih x.1 y.1 h₁
    refine ⟨?_,?_,?_⟩
    · change Segment.join (pack n (replace n x.1 y.1)) y.2 = _
      rw [h₄]
      exact h₃
    · change y.2.size :: sizes n (replace n x.1 y.1) = x.2.size :: sizes n x.1
      exact congrArg₂ List.cons h₂ h₅
    · have hu : Segment.split y.1 y.2 (pack (n+1) x) = (pack n x.1, x.2) :=
        Segment.split_undo (pack n x.1) x.2 z hz
      change replace (n+1) (replace n x.1 y.1, y.2) (pack (n+1) x) = _
      simp only [replace, h₄, hu, h₆]
      rfl

def move (n : ℕ) (x : Bundle n) (q : ℤ) : Bundle n :=
  replace n x ((pack n x).atWeight q)

theorem move_spec (n : ℕ) (x : Bundle n) {q : ℤ} (hq : Closer (pack n x).weight q) :
    (pack n (move n x q)).weight = q ∧ (pack n (move n x q)).size = (pack n x).size ∧
    sizes n (move n x q) = sizes n x ∧ move n (move n x q) (pack n x).weight = x := by
  obtain ⟨hs,hw⟩ := Segment.atWeight_spec _ hq
  obtain ⟨hp,hl,hu⟩ := replace_spec n x _ hs
  have hr : Closer (pack n x).weight (pack n x).weight := ⟨rfl,le_rfl⟩
  have hi : ((pack n x).atWeight q).atWeight (pack n x).weight = pack n x := by
    have h := Segment.atWeight_spec _ hr
    convert Segment.ext_size_weight h.1 h.2 using 1
    rw [Segment.atWeight, hs]
    rfl
  refine ⟨by rw [move, hp, hw], by rw [move, hp, hs], hl, ?_⟩
  rw [move, move, hp, hi]
  exact hu

end Bundle
end HookLean.Young.Double
