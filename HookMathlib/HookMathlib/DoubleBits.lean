import HookMathlib.DoubleCube

/-!
# Three bits as a symmetric chain

The two directed edges of one diagonal contribute weights `+2` and
`-2`. Adjoin a loop of weight zero. Each degree determines a single
chain and its position determines all three bits.
-/

namespace HookLean.Young.Double

@[ext] structure Bits where
  plus : ℕ
  middle : ℕ
  minus : ℕ

namespace Bits

def Good (b : Bits) := b.plus ≤ 1 ∧ b.middle ≤ 1 ∧ b.minus ≤ 1

def track (b : Bits) : Track :=
  let d := b.plus + b.middle + b.minus
  let h := if d = 1 ∨ d = 2 then 1 else 0
  ⟨d, ⟨h + b.plus - b.minus, h + b.minus - b.plus⟩⟩

theorem valid {b : Bits} (h : b.Good) : b.track.Valid 3 := by
  unfold Good at h
  simp only [track, Track.Valid, Segment.size]
  by_cases hd : b.plus + b.middle + b.minus = 1 ∨ b.plus + b.middle + b.minus = 2
  · simp only [hd, ↓reduceIte]; omega
  · simp only [hd, ↓reduceIte]; omega

theorem weight {b : Bits} (h : b.Good) :
    b.track.segment.weight = 2 * ((b.plus : ℤ) - b.minus) := by
  unfold Good at h
  simp only [track, Segment.weight]
  split <;> omega

theorem track_inj {b c : Bits} (hb : b.Good) (hc : c.Good) (he : b.track = c.track) : b = c := by
  have hd := congrArg Track.degree he
  have hw := congrArg (fun x : Track => x.segment.weight) he
  rw [weight hb, weight hc] at hw
  simp only [track] at hd
  unfold Good at hb hc
  ext <;> omega

def ofTrack (x : Track) : Bits :=
  if x.degree = 0 then ⟨0,0,0⟩
  else if x.degree = 3 then ⟨1,1,1⟩
  else if x.segment.pos = 0 then ⟨0,x.degree-1,1⟩
  else if x.segment.neg = 0 then ⟨1,x.degree-1,0⟩
  else ⟨x.degree-1,2-x.degree,x.degree-1⟩

theorem ofTrack_good {x : Track} (hx : x.Valid 3) : (ofTrack x).Good := by
  unfold Track.Valid at hx
  unfold ofTrack
  split_ifs <;> simp only [Good] <;> omega

theorem ofTrack_track {x : Track} (hx : x.Valid 3) : (ofTrack x).track = x := by
  have hw := weight (ofTrack_good hx)
  have hd : (ofTrack x).track.degree = x.degree := by
    have := hx.1
    unfold ofTrack
    split_ifs <;> simp only [track] <;> omega
  apply Track.ext hd
  apply Segment.ext_size_weight
  · rw [(valid (ofTrack_good hx)).2, hx.2, hd]
  · rw [hw]
    have := hx.1
    have hs := hx.2
    unfold Segment.size at hs
    unfold Segment.weight ofTrack
    split_ifs <;> dsimp only <;> split at hs <;> omega

theorem track_ofTrack {b : Bits} (hb : b.Good) : ofTrack b.track = b :=
  track_inj (ofTrack_good (valid hb)) hb (ofTrack_track (valid hb))

end Bits
end HookLean.Young.Double
