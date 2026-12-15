import HookMathlib.DoubleBits
import HookMathlib.SquareData

/-!
# Matrix flows as cube weights

Use the three weight coordinates of Section 9. The unrestricted cells
give the eight cube entries. In each of the row and column groups, the
two directed non-loop cells and one loop contribute three bits. A final
loop contributes only to the total degree.
-/

namespace HookLean.Young.Double
open Square

def balanced (δ : Side 2 → ℤ) := δ A + δ B + δ C + δ D = 0
def coordP (δ : Side 2 → ℤ) := δ A - δ C
def coordQ (δ : Side 2 → ℤ) := δ D - δ B
def coordS (δ : Side 2 → ℤ) := δ A + δ C

theorem coord_injective {δ ε : Side 2 → ℤ} (hδ : balanced δ) (hε : balanced ε)
    (hp : coordP δ = coordP ε) (hq : coordQ δ = coordQ ε) (hs : coordS δ = coordS ε) :
    δ = ε := by
  unfold balanced at hδ hε
  unfold coordP at hp
  unfold coordQ at hq
  unfold coordS at hs
  funext p
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;> omega

def excess (M : Square.Matrix) (p : Side 2) := (rowSum M p : ℤ) - colSum M p

theorem excess_balanced (M : Square.Matrix) : balanced (excess M) := by
  simp only [balanced, excess, rowSum_eq, colSum_eq]
  omega

def rowBits (M : Square.Matrix) : Bits := ⟨M (A,C), M (C,C), M (C,A)⟩
def colBits (M : Square.Matrix) : Bits := ⟨M (D,B), M (B,B), M (B,D)⟩

structure Ready (M : Square.Matrix) : Prop where
  row : (rowBits M).Good
  col : (colBits M).Good
  loop : M (D,D) ≤ 1
  deleted : M (A,A) = 0

def asCube (M : Square.Matrix) : Cube :=
  ⟨⟨M (A,B),M (C,B)⟩,⟨M (B,C),M (B,A)⟩,⟨M (D,C),M (D,A)⟩,⟨M (A,D),M (C,D)⟩,
    (rowBits M).track, (colBits M).track, ⟨0,⟨0,0⟩⟩, M (D,D)⟩

def asMatrix (u : Cube) : Square.Matrix :=
  let x := Bits.ofTrack u.x
  let y := Bits.ofTrack u.y
  matrix (vertex 0 u.a.pos x.plus u.d.pos)
    (vertex u.b.neg y.middle u.b.pos y.minus)
    (vertex x.minus u.a.neg x.middle u.d.neg)
    (vertex u.c.neg y.plus u.c.pos u.loop)

variable {M : Square.Matrix} {u : Cube} {j : ℕ} {δ : Side 2 → ℤ}

theorem asMatrix_asCube (h : Ready M) : asMatrix (asCube M) = M := by
  simp only [asMatrix, asCube, Bits.track_ofTrack h.row, Bits.track_ofTrack h.col]
  rw [← h.deleted]
  exact matrix_eq _

private theorem zeroTrack (h : u.z.Valid 0) : (⟨0,⟨0,0⟩⟩ : Track) = u.z := by
  have hd := Nat.eq_zero_of_le_zero h.1
  have hs := h.2
  simp [hd, Segment.size] at hs
  exact Track.ext hd.symm (Segment.ext hs.1.symm hs.2.symm)

theorem asCube_asMatrix (h : u.Good j 3 3 0) : asCube (asMatrix u) = u := by
  change (⟨u.a,u.b,u.c,u.d,(Bits.ofTrack u.x).track,(Bits.ofTrack u.y).track,
    ⟨0,⟨0,0⟩⟩,u.loop⟩ : Cube) = u
  rw [Bits.ofTrack_track h.xvalid, Bits.ofTrack_track h.yvalid, zeroTrack h.zvalid]

theorem asMatrix_ready (h : u.Good j 3 3 0) : Ready (asMatrix u) :=
  ⟨Bits.ofTrack_good h.xvalid, Bits.ofTrack_good h.yvalid, h.bit, rfl⟩

theorem asCube_degree (h : Ready M) : (asCube M).degree = ∑ p, rowSum M p := by
  simp only [asCube, Cube.degree, Segment.size, Bits.track, rowBits, colBits, sum_vertices,
    rowSum_eq, h.deleted]
  omega

theorem asCube_P (h : Ready M) : (asCube M).P = coordP (excess M) := by
  simp only [asCube, Cube.P, Bits.weight h.row]
  simp only [Segment.weight, rowBits,
    coordP, excess, rowSum_eq, colSum_eq]
  omega

theorem asCube_Q (h : Ready M) : (asCube M).Q = coordQ (excess M) := by
  simp only [asCube, Cube.Q, Bits.weight h.col]
  simp only [Segment.size, colBits,
    coordQ, excess, rowSum_eq, colSum_eq]
  omega

theorem asCube_S (M : Square.Matrix) : (asCube M).S = coordS (excess M) := by
  simp only [asCube, Cube.S, Segment.size, Segment.weight, coordS, excess, rowSum_eq, colSum_eq]
  omega

theorem ready_flow (F : Flow 2 j δ) : Ready F.val := by
  have h := F.property.1.cap
  exact ⟨⟨h A C rfl,h C C rfl,h C A rfl⟩,⟨h D B rfl,h B B rfl,h B D rfl⟩,
    h D D rfl, F.property.2 _ rfl rfl⟩

theorem Ready.cap (h : Ready M) (p q : Side 2) (he : p.1 = q.1) : M (p,q) ≤ 1 := by
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
    rcases vertex_cases q with rfl | rfl | rfl | rfl <;>
    first | exact h.row.1 | exact h.row.2.1 | exact h.row.2.2 | exact h.col.1 |
      exact h.col.2.1 | exact h.col.2.2 | exact h.loop | exact h.deleted.trans_le (Nat.zero_le _) |
      exact absurd he (by decide)

theorem Ready.diag (h : Ready M) (p : Side 2) (hp : p.1 = false) (hi : p.2.val = 0) :
    M (p,p) = 0 := by
  rw [show p = A from Prod.ext hp (Fin.ext hi), h.deleted]

theorem balanced_of_flow (F : Flow 2 j δ) : balanced δ := by
  have he : excess F.val = δ := funext F.property.1.div
  exact he ▸ excess_balanced F.val

theorem asCube_at (F : Flow 2 j δ) :
    Cube.At j 3 3 0 (coordP δ) (coordQ δ) (coordS δ) (asCube F.val) := by
  have h := ready_flow F
  have he : excess F.val = δ := funext F.property.1.div
  exact ⟨⟨(asCube_degree h).trans F.property.1.total, Bits.valid h.row, Bits.valid h.col,
    ⟨le_rfl, rfl⟩, h.loop⟩, (asCube_P h).trans (congrArg coordP he),
    (asCube_Q h).trans (congrArg coordQ he), (asCube_S _).trans (congrArg coordS he)⟩

theorem asMatrix_flow (hδ : balanced δ) (h : Cube.At j 3 3 0 (coordP δ) (coordQ δ) (coordS δ) u) :
    IsFlow j δ (asMatrix u) := by
  have hr := asMatrix_ready h.toGood
  have he := asCube_asMatrix h.toGood
  have hd : excess (asMatrix u) = δ := by
    apply coord_injective (excess_balanced _) hδ
    · rw [← asCube_P hr, he, h.first]
    · rw [← asCube_Q hr, he, h.second]
    · rw [← asCube_S, he, h.third]
  exact ⟨by rw [← asCube_degree hr, he, h.total], congrFun hd, hr.cap⟩

/-- The three coordinates determine the divergence, so each weight space
is exactly the set of matrix flows with that divergence. -/
def cubeEquiv (j : ℕ) (hδ : balanced δ) :
    Flow 2 j δ ≃ Cube.Space j 3 3 0 (coordP δ) (coordQ δ) (coordS δ) where
  toFun F := ⟨asCube F.val,asCube_at F⟩
  invFun x := ⟨asMatrix x.val,asMatrix_flow hδ x.property,(asMatrix_ready x.property.toGood).diag⟩
  left_inv F := Subtype.ext (asMatrix_asCube (ready_flow F))
  right_inv x := Subtype.ext (asCube_asMatrix x.property.toGood)

end HookLean.Young.Double
