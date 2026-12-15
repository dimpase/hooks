import HookMathlib.SquareData

/-!
# Square coordinates form a degree-preserving bijection

An unrestricted pair is recovered from its difference and minimum.
The divergence equations at three vertices determine the remaining
differences. This gives an actual bijection with the original flows.
-/

namespace HookLean.Young.Square

variable {h : ℤ} {j : ℕ}

def flowOf (h : ℤ) (x : Fiber (grade h) j) : Flow 2 j (squareDelta h) :=
  ⟨decode h x.val, ⟨(degree_decode h x.val).trans x.property,
    divergence_decode h x.val, cap_decode h x.val⟩, deleted_decode h x.val⟩

private def bit (x : Flow 2 j (squareDelta h)) (p q : Side 2) (he : p.1 = q.1) : Fin 2 :=
  ⟨x.val (p,q), Nat.lt_succ_of_le (x.property.1.cap p q he)⟩

def bitsOf (x : Flow 2 j (squareDelta h)) : Bits :=
  (((bit x A C rfl, bit x C A rfl),(bit x B D rfl, bit x D B rfl)),
    bit x B B rfl, bit x C C rfl, bit x D D rfl)

def clockwise (M : Matrix) (p q : Side 2) : ℤ := (M (p,q) : ℤ) - M (q,p)

def encode (x : Flow 2 j (squareDelta h)) : Payload :=
  let M := x.val
  (min (M (A,B)) (M (B,A)), min (M (B,C)) (M (C,B)),
   min (M (C,D)) (M (D,C)), min (M (D,A)) (M (A,D)), clockwise M D A, bitsOf x)

/-- The three forced differences around the square. -/
theorem differences (x : Flow 2 j (squareDelta h)) :
    top h (clockwise x.val D A) (bitsOf x) = clockwise x.val A B ∧
    right (clockwise x.val D A) (bitsOf x) = clockwise x.val B C ∧
    bottom (clockwise x.val D A) (bitsOf x) = clockwise x.val C D := by
  have ha := x.property.1.div A
  have hb := x.property.1.div B
  have hc := x.property.1.div C
  simp only [rowSum_eq, colSum_eq, delta_A, delta_B, delta_C] at ha hb hc
  simp only [top, right, bottom, clockwise, u, v, bitsOf, bit]
  omega

theorem decode_encode (x : Flow 2 j (squareDelta h)) : decode h (encode x) = x.val := by
  obtain ⟨ht,hr,hb⟩ := differences x
  have hd : x.val (A,A) = 0 := x.property.2 A rfl rfl
  have hm := matrix_eq x.val
  rw [hd] at hm
  simp only [encode, decode, ht, hr, hb]
  simp only [clockwise, plus_pair, minus_pair]
  exact hm

theorem encode_degree (x : Flow 2 j (squareDelta h)) : grade h (encode x) = j := by
  rw [← degree_decode, decode_encode]
  exact x.property.1.total

theorem encode_flowOf (x : Fiber (grade h) j) : encode (flowOf h x) = x.val := by
  rcases x with ⟨⟨i,k,l,m,q,b⟩,hx⟩
  simp only [encode, flowOf, decode, matrix, vertex_A, vertex_B, vertex_C, vertex_D,
    min_pair, clockwise, plus_sub_minus, Prod.mk.injEq, true_and]
  rfl

def flowEquiv (h : ℤ) (j : ℕ) : Flow 2 j (squareDelta h) ≃ Fiber (grade h) j where
  toFun x := ⟨encode x, encode_degree x⟩
  invFun := flowOf h
  left_inv x := Subtype.ext (decode_encode x)
  right_inv x := Subtype.ext (encode_flowOf x)

theorem card_flow (h : ℤ) (j : ℕ) :
    (Nat.card (Flow 2 j (squareDelta h)) : ℤ) = count (grade h) j :=
  congrArg Nat.cast (Nat.card_congr (flowEquiv h j))

theorem finite_grade (h : ℤ) : LocallyFinite (grade h) :=
  fun j => Finite.of_equiv _ (flowEquiv h j)

theorem finite_basis (h : ℤ) : LocallyFinite (basis h) :=
  gap_finite (gap_finite (gap_finite (gap_finite (finite_grade h))))

theorem clear_grade (h : ℤ) : clear (count (grade h)) = diff 4 (count (basis h)) := by
  have h1 := gap_finite (finite_grade h)
  have h2 := gap_finite h1
  have h3 := gap_finite h2
  rw [clear, grade, diff_gap (finite_grade h), diff_gap h1, diff_gap h2, diff_gap h3]

end HookLean.Young.Square
