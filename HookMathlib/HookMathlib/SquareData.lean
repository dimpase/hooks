import HookMathlib.SquareSeries

/-!
# Coordinates for the two central flows

Use clockwise vertex order `A, B, C, D = R₁, C₂, R₂, C₁`. The two
diagonals have differences `u, v` in the downward directions. Given
the difference `q` on `D → A`, the other three differences are forced.
One free natural number on each side records the common increment of
the two opposite entries. The seven remaining entries are binary.
-/

namespace HookLean.Young

/-- Excess `(h,0,0,-h)` in row-row-column-column order. -/
def squareDelta (h : ℤ) : Side 2 → ℤ := fun p =>
  if p = (false,0) then h else if p = (true,1) then -h else 0

namespace Square

def A : Side 2 := (false,0)
def B : Side 2 := (true,1)
def C : Side 2 := (false,1)
def D : Side 2 := (true,0)

theorem vertex_cases (p : Side 2) : p = A ∨ p = B ∨ p = C ∨ p = D := by
  rcases p with ⟨b,i⟩
  have hi : i = 0 ∨ i = 1 := by omega
  cases b <;> rcases hi with rfl | rfl <;> decide

@[simp] theorem delta_A (h : ℤ) : squareDelta h A = h := rfl
@[simp] theorem delta_B (h : ℤ) : squareDelta h B = -h := rfl
@[simp] theorem delta_C (h : ℤ) : squareDelta h C = 0 := rfl
@[simp] theorem delta_D (h : ℤ) : squareDelta h D = 0 := rfl

theorem sum_vertices (f : Side 2 → ℕ) : ∑ p, f p = f A + f B + f C + f D := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, A, B, C, D]
  omega

abbrev Matrix := Side 2 × Side 2 → ℕ

theorem rowSum_eq (M : Matrix) (p : Side 2) :
    rowSum M p = M (p,A) + M (p,B) + M (p,C) + M (p,D) :=
  sum_vertices fun q => M (p,q)

theorem colSum_eq (M : Matrix) (p : Side 2) :
    colSum M p = M (A,p) + M (B,p) + M (C,p) + M (D,p) :=
  sum_vertices fun q => M (q,p)

def vertex {α : Type*} (a b c d : α) (p : Side 2) : α :=
  if p.1 then (if p.2 = 0 then d else b) else (if p.2 = 0 then a else c)

variable {α : Type*}

@[simp] theorem vertex_A (a b c d : α) : vertex a b c d A = a := rfl
@[simp] theorem vertex_B (a b c d : α) : vertex a b c d B = b := rfl
@[simp] theorem vertex_C (a b c d : α) : vertex a b c d C = c := rfl
@[simp] theorem vertex_D (a b c d : α) : vertex a b c d D = d := rfl

def matrix (a b c d : Side 2 → ℕ) : Matrix := fun p => vertex a b c d p.1 p.2

theorem matrix_eq (M : Matrix) :
    matrix (vertex (M (A,A)) (M (A,B)) (M (A,C)) (M (A,D)))
      (vertex (M (B,A)) (M (B,B)) (M (B,C)) (M (B,D)))
      (vertex (M (C,A)) (M (C,B)) (M (C,C)) (M (C,D)))
      (vertex (M (D,A)) (M (D,B)) (M (D,C)) (M (D,D))) = M := by
  funext p
  rcases p with ⟨i,j⟩
  rcases vertex_cases i with rfl | rfl | rfl | rfl <;>
    rcases vertex_cases j with rfl | rfl | rfl | rfl <;> rfl

/-- Four directed diagonal bits, followed by the three loops `B,C,D`. -/
abbrev Bits := ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) × (Fin 2 × Fin 2 × Fin 2)

def u (b : Bits) : ℤ := (b.1.1.1.val : ℤ) - b.1.1.2.val
def v (b : Bits) : ℤ := (b.1.2.1.val : ℤ) - b.1.2.2.val

def ones (b : Bits) : ℕ :=
  b.1.1.1.val + b.1.1.2.val + b.1.2.1.val + b.1.2.2.val + b.2.1.val + b.2.2.1.val + b.2.2.2.val

def top (h q : ℤ) (b : Bits) : ℤ := q + h - u b
def right (q : ℤ) (b : Bits) : ℤ := q - u b - v b
def bottom (q : ℤ) (b : Bits) : ℤ := q - v b

/-- Degree before incrementing any of the four sides. -/
def basis (h : ℤ) : ℤ × Bits → ℕ := fun x =>
  ones x.2 + (top h x.1 x.2).natAbs + (right x.1 x.2).natAbs +
    (bottom x.1 x.2).natAbs + x.1.natAbs

abbrev Payload := ℕ × ℕ × ℕ × ℕ × ℤ × Bits

def grade (h : ℤ) : Payload → ℕ := gap 2 (gap 2 (gap 2 (gap 2 (basis h))))

def plus (q : ℤ) (k : ℕ) : ℕ := q.toNat + k
def minus (q : ℤ) (k : ℕ) : ℕ := (-q).toNat + k

theorem plus_sub_minus (q : ℤ) (k : ℕ) : (plus q k : ℤ) - minus q k = q := by
  unfold plus minus
  omega

theorem plus_add_minus (q : ℤ) (k : ℕ) : plus q k + minus q k = q.natAbs + 2*k := by
  unfold plus minus
  omega

theorem min_pair (q : ℤ) (k : ℕ) : min (plus q k) (minus q k) = k := by
  unfold plus minus
  omega

theorem plus_pair (a b : ℕ) : plus ((a : ℤ) - b) (min a b) = a := by unfold plus; omega
theorem minus_pair (a b : ℕ) : minus ((a : ℤ) - b) (min a b) = b := by unfold minus; omega

/-- Fill the four edges, the two diagonals and the three binary loops. -/
def decode (h : ℤ) : Payload → Matrix
  | (i,j,k,l,q,b) =>
    matrix (vertex 0 (plus (top h q b) i) b.1.1.1.val (minus q l))
      (vertex (minus (top h q b) i) b.2.1.val (plus (right q b) j) b.1.2.1.val)
      (vertex b.1.1.2.val (minus (right q b) j) b.2.2.1.val (plus (bottom q b) k))
      (vertex (plus q l) b.1.2.2.val (minus (bottom q b) k) b.2.2.2.val)

theorem degree_decode (h : ℤ) (x : Payload) :
    ∑ p, rowSum (decode h x) p = grade h x := by
  rcases x with ⟨i,j,k,l,q,b⟩
  have ha := plus_add_minus (top h q b) i
  have hb := plus_add_minus (right q b) j
  have hc := plus_add_minus (bottom q b) k
  have hd := plus_add_minus q l
  rw [sum_vertices]
  simp only [rowSum_eq, decode, matrix, vertex_A, vertex_B, vertex_C, vertex_D,
    grade, gap, basis, ones]
  omega

theorem divergence_decode (h : ℤ) (x : Payload) (p : Side 2) :
    (rowSum (decode h x) p : ℤ) - colSum (decode h x) p = squareDelta h p := by
  rcases x with ⟨i,j,k,l,q,b⟩
  have ha := plus_sub_minus (top h q b) i
  have hb := plus_sub_minus (right q b) j
  have hc := plus_sub_minus (bottom q b) k
  have hd := plus_sub_minus q l
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
    simp only [rowSum_eq, colSum_eq, decode, matrix, vertex_A, vertex_B, vertex_C, vertex_D,
      delta_A, delta_B, delta_C, delta_D, top, right, bottom, u, v] at * <;> omega

theorem cap_decode (h : ℤ) (x : Payload) (p q : Side 2) (hpq : p.1 = q.1) :
    decode h x (p,q) ≤ 1 := by
  rcases x with ⟨i,j,k,l,r,b⟩
  rcases vertex_cases p with rfl | rfl | rfl | rfl <;>
    rcases vertex_cases q with rfl | rfl | rfl | rfl <;>
      first | contradiction | simp [decode, matrix]
  all_goals omega

theorem deleted_decode (h : ℤ) (x : Payload) (p : Side 2) (hs : p.1 = false) (hi : p.2.val = 0) :
    decode h x (p,p) = 0 := by
  have hp : p = A := Prod.ext hs (Fin.ext hi)
  rw [hp]
  rfl

end Square
end HookLean.Young
