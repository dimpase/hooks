import HookLean.InputSize
import HookLean.RankFactor

/-!
# Normalization of ordinary binary Frobenius input

The two-stage algorithm computes the size from one axis and then
pads every tape to its bit length. The resulting size tape is also
the input for the all-hook expansion. No size, width or rank is
required as an argument to `normalize`.

`normalize_correct` covers the canonical input and `normalize_spec`
also allows independently omitting the zero bit at any zero coordinate.
The shared cost bound is `(128*k+12)*L` for three axes of rank at most
`k`. It includes scanning the first axis twice.
-/

namespace HookLean.Input
open Packed.Bits TreeWork

/-- Four binary outputs. Width is available from the first tape. -/
structure Prepared where
  size : Tape
  a : Axis
  b : Axis
  c : Axis
deriving Repr, DecidableEq

def Prepared.width (p : Prepared) : Nat := p.size.length

/-- Normalize without any integer conversions. Reserve six units to
start the scans and assemble the four output tapes or tape lists. -/
def normalize (a b c : Axis) : Prepared × Nat :=
  let s := gather a
  let x := padAxis s.1 a
  let y := padAxis s.1 b
  let z := padAxis s.1 c
  (⟨s.1,x.1,y.1,z.1⟩, s.2+x.2+y.2+z.2+6)

def factor (k : Nat) : Nat := 128*k+12

theorem factor_rank : BitModel.RankBound factor :=
  ((BitModel.RankBound.const 128).mul BitModel.RankBound.self).add
    (BitModel.RankBound.const 12)

/-- Read the numerical coordinates of a list of tapes. This is a
specification, separate from the algorithm. -/
def decodeAxis (a : Axis) : Paired.Axis := a.map fun x => (decode x.1, decode x.2)

theorem decodeAxis_encodeAxis (xs : Paired.Axis) (n : Nat) (hn : Paired.size xs ≤ n) :
    decodeAxis (encodeAxis (bits n) xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hs : x.1+x.2+1+Paired.size xs ≤ n := by
      simpa only [Paired.size, List.map_cons, List.sum_cons] using hn
    have hp := lt_capacity n
    change (decode (encode (bits n) x.1),decode (encode (bits n) x.2)) ::
      decodeAxis (encodeAxis (bits n) xs) = _
    rw [decode_encode (by omega), decode_encode (by omega), ih (by omega)]

/-- The width and all four values are preserved exactly, including
when one or more inputs are empty. -/
def Prepared.Correct (p : Prepared) (n : Nat) (a b c : Paired.Axis) : Prop :=
  decode p.size = n ∧ p.width = bits n ∧
  decodeAxis p.a = a ∧ decodeAxis p.b = b ∧ decodeAxis p.c = c

private theorem work_bound (k L d e f s : Nat) (hL : 0 < L)
    (hd : d ≤ k) (he : e ≤ k) (hf : f ≤ k) (hs : s ≤ d*(32*L+12)+3) :
    s + (d*(20*L+8)+1) + (e*(20*L+8)+1) + (f*(20*L+8)+1) + 6 ≤ factor k * L := by
  have hs' := Nat.le_trans hs (Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) 3)
  have ha := Nat.mul_le_mul_right (20*L+8) hd
  have hb := Nat.mul_le_mul_right (20*L+8) he
  have hc := Nat.mul_le_mul_right (20*L+8) hf
  have h (x y : Nat) : k*(x*L+y) = x*(k*L)+k*y := by rw [Nat.mul_add, Nat.mul_left_comm]
  rw [h] at hs' ha hb hc
  rw [factor, Nat.add_mul, Nat.mul_assoc]
  have := Nat.le_mul_of_pos_right k hL
  omega

/-- General input relation, with either zero convention at every
coordinate. All coordinates fit, so padding never loses a bit. -/
theorem normalize_spec (k n : Nat) {ps qs rs : Axis} {a b c : Paired.Axis}
    (hp : Represents ps a) (hq : Represents qs b) (hr : Represents rs c)
    (ha : Paired.size a = n) (hb : Paired.size b ≤ n) (hc : Paired.size c ≤ n)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    let x := normalize ps qs rs
    x.1 = ⟨encode (bits n) n, encodeAxis (bits n) a,
      encodeAxis (bits n) b, encodeAxis (bits n) c⟩ ∧
    x.2 ≤ factor k * bits n ∧ x.1.Correct n a b c := by
  obtain ⟨hs,hw⟩ := gather_correct hp ha
  simp only [normalize, hs, padAxis_spec _ hp, padAxis_spec _ hq, padAxis_spec _ hr,
    encode_length]
  exact ⟨trivial, work_bound _ _ _ _ _ _ (Nat.succ_pos _) hd he hf hw,
    decode_bits _, encode_length .., decodeAxis_encodeAxis a n (Nat.le_of_eq ha),
    decodeAxis_encodeAxis b n hb, decodeAxis_encodeAxis c n hc⟩

/-- The canonical unpadded encoding is accepted directly. -/
theorem normalize_correct (k n : Nat) (a b c : Paired.Axis)
    (ha : Paired.size a = n) (hb : Paired.size b ≤ n) (hc : Paired.size c ≤ n)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) :
    let x := normalize (raw a) (raw b) (raw c)
    x.1 = ⟨encode (bits n) n, encodeAxis (bits n) a,
      encodeAxis (bits n) b, encodeAxis (bits n) c⟩ ∧
    x.2 ≤ factor k * bits n := by
  have h := normalize_spec k n (represents_raw a) (represents_raw b) (represents_raw c)
    ha hb hc hd he hf
  exact ⟨h.1,h.2.1⟩

/-- Two input axes suffice for the all-hook list. An empty third axis
costs only its end test and yields the empty list. -/
theorem normalize_pair (k n : Nat) (a b : Paired.Axis)
    (ha : Paired.size a = n) (hb : Paired.size b ≤ n)
    (hd : a.length ≤ k) (he : b.length ≤ k) :
    let x := normalize (raw a) (raw b) []
    x.1 = ⟨encode (bits n) n, encodeAxis (bits n) a, encodeAxis (bits n) b, []⟩ ∧
    x.2 ≤ factor k * bits n :=
  normalize_correct k n a b [] ha hb (Nat.zero_le _) hd he (Nat.zero_le _)

end HookLean.Input
