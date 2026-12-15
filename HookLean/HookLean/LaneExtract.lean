import HookLean.LaneShift

/-!
# Packed sparse carry tables

On the selected parity class, subtracting the packed target digit
makes every field even. One division of the entire key by two then
performs all the coordinate divisions.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat} {b : Vec m}

def digitWord (b t : Vec m) (j : Nat) := pack b fun i => digit (t i) j

structure Selection (b : Vec m) where
  mask : Nat
  pattern : Nat
  valid : ∀ k : Key b, k.val &&& mask = pattern → Valid b ((k.val - pattern) / 2)

def halve (p : Selection b) (k : Key b) : Option (Key b) :=
  if hs : k.val &&& p.mask = p.pattern then some ⟨(k.val - p.pattern) / 2, p.valid k hs⟩ else none

@[noinline] def selection (b t : Vec m) (j : Nat) : Selection b :=
  .mk (low b) (digitWord b t j) (by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := represent k
    change pack b x &&& low b = digitWord b t j at hk
    rw [low_eq hx] at hk
    refine ⟨fun i => x i / 2, fun i => Nat.le_trans (Nat.div_le_self _ _) (hx i), ?_⟩
    change _ = (pack b x - digitWord b t j) / 2
    rw [split b x, hk]
    omega)

theorem pack_pick (b t w : Vec m) (j : Nat) :
    pack b (pick t j w) = digitWord b t j + 2 * pack b w := by
  rw [digitWord, pack_twice, pack_add]
  rfl

theorem halve_pack (t w : Vec m) (j : Nat) (hw : Inside b w)
    (k : Key b) (h : halve (selection b t j) k = some (key w hw)) :
    k.val = pack b (pick t j w) := by
  obtain ⟨x,hx,rfl⟩ := represent k
  unfold halve selection at h
  split at h
  · next hs =>
    change pack b x &&& low b = digitWord b t j at hs
    rw [low_eq hx] at hs
    rw [Option.some.injEq, Subtype.ext_iff] at h
    change (pack b x - digitWord b t j) / 2 = pack b w at h
    change pack b x = pack b (pick t j w)
    rw [pack_pick]
    have := split b x
    omega
  · contradiction

theorem halve_eq (t w : Vec m) (j : Nat) (hw : Inside b w)
    (hp : Inside b (pick t j w)) (k : Key b) :
    halve (selection b t j) k = some (key w hw) ↔ k = key (pick t j w) hp := by
  constructor
  · exact fun h => Subtype.ext (halve_pack t w j hw k h)
  · rintro rfl
    have hs : (key (pick t j w) hp).val &&& low b = digitWord b t j := by
      change pack b (pick t j w) &&& low b = _
      rw [low_eq hp]
      congr 1
      funext i
      simp only [pick, Nat.add_mul_mod_self_left, digit, Nat.mod_mod]
    unfold halve selection
    dsimp only
    rw [dite_eq_left hs, Option.some.injEq, Subtype.ext_iff]
    change (pack b (pick t j w) - digitWord b t j) / 2 = pack b w
    rw [pack_pick]
    omega

def extract (t : Vec m) (j : Nat) (T : States b) : States b :=
  let p := selection b t j
  transport (halve p) 1 T ∅

theorem extract_value (t : Vec m) (j : Nat) (T : States b) (w : Vec m)
    (hw : Inside b w) (hp : Inside b (pick t j w)) :
    (extract t j T).getD (key w hw) 0 = T.getD (key (pick t j w) hp) 0 := by
  rw [extract, transport_hit _ _ _ _ _ _ (halve_eq _ _ _ hw hp),
    HashMap.getD_empty, Int.one_mul, Int.zero_add]

theorem extract_miss (t : Vec m) (j : Nat) (T : States b) (w : Vec m)
    (hw : Inside b w) (hp : ¬ Inside b (pick t j w)) :
    (extract t j T).getD (key w hw) 0 = 0 := by
  have hf : Fits b (pick t j w) := by
    intro i
    rw [base_eq]
    unfold pick
    have : digit (t i) j < 2 := Nat.mod_lt _ (by decide)
    have := flag_gt (b i)
    have := hw i
    omega
  rw [extract, transport_miss, HashMap.getD_empty]
  intro k h
  obtain ⟨x, hx, rfl⟩ := represent k
  have he := (pack_eq (fits hx) hf).mp (halve_pack _ _ _ _ _ h)
  exact hp fun i => (he i) ▸ hx i

def atZero (T : States b) := T.getD (key zero (zero_inside b)) 0

end HookLean.Sparse.Lanes
