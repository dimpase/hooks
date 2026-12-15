import HookLean.LaneExtract

/-!
# Bounding the field widths independently of the bit length

Clip each row to its original target and a uniform temporary
value from the carry bound. Only the target bits for the current digit
affect the parity test. This keeps the keys small for huge partitions.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat} {b : Vec m}

theorem materialize (v : Vec m) : (Vector.ofFn v).get = v := by
  funext i
  exact Vector.getElem_ofFn i.isLt

/-- The extra one allows zero rows, including the empty system. -/
def layout (A : List (Column m)) (t : Vec m) : Vector Nat m :=
  Vector.ofFn fun i => min (t i) (2 * rowSum A i + 1)

def clip (b c : Vec m) : Vector Nat m := Vector.ofFn fun i => min (b i) (c i)

theorem clip_le (b c : Vec m) : Inside b (clip b c).get := by
  rw [clip, materialize]
  exact fun _ => Nat.min_le_left _ _

theorem clip_right {w c : Vec m} (h : Inside (clip b c).get w) : Inside c w := by
  rw [clip, materialize] at h
  exact fun i => Nat.le_trans (h i) (Nat.min_le_right _ _)

theorem clip_both {w c : Vec m} (hb : Inside b w) (hc : Inside c w) :
    Inside (clip b c).get w := by
  rw [clip, materialize]
  exact fun i => Nat.le_min.mpr ⟨hb i, hc i⟩

theorem picked_inside {t B w : Vec m} {A : List (Column m)} {j : Nat}
    (hp : Inside B (pick t j w)) (hn : table A t (j+1) w ≠ 0) :
    Inside (layout A B).get (pick t j w) := by
  rw [layout, materialize]
  intro i
  apply Nat.le_min.mpr
  refine ⟨hp i, ?_⟩
  have := carry_bound A t (rowSum A i+1) (by omega) i (by omega) (j+1) w hn
  have : digit (t i) j < 2 := Nat.mod_lt _ (by decide)
  unfold pick
  omega

/-- The box before the scan and the box after the extraction can differ.
This also allows the shared tree to specify a range of hook targets. -/
theorem extract_agrees {t B c d : Vec m} {A : List (Column m)} {j : Nat}
    {T : States (layout A B).get}
    (hc : Inside B c) (hd : ∀ w, Inside d w → Inside c (pick t j w))
    (h : ∀ w, Inside (clip (layout A B).get c).get (pick t j w) →
      ∀ hp : Inside (layout A B).get (pick t j w),
        T.getD (key (pick t j w) hp) 0 = scan 1 (active A j) (table A t j) (pick t j w)) :
    Agrees (clip (layout A B).get d).get (extract t j T) (table A t (j+1)) := by
  intro w hw hb
  have hp := hd w (clip_right hw)
  by_cases hf : Inside (layout A B).get (pick t j w)
  · rw [extract_value _ _ _ _ hb hf, table]
    exact h _ (clip_both hf hp) _
  · rw [extract_miss _ _ _ _ hb hf]
    exact Eq.symm (Classical.byContradiction fun hn => hf (picked_inside (within hc hp) hn))

end HookLean.Sparse.Lanes
