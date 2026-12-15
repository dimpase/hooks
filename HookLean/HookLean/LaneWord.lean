import HookLean.SparseDigits

/-!
# Carry vectors in disjoint binary fields

Each coordinate has a fixed field just wide enough for its original
target and one extra bit. The encoding is linear before any field
bounds are assumed. The bounds are used for uniqueness and masking.
-/

namespace HookLean.Sparse.Lanes
open Carry

variable {m : Nat}

def flag (c : Nat) := 2 ^ (c.log2 + 1)
def base (c : Nat) := 2 ^ (c.log2 + 1 + 1)

theorem flag_gt (c : Nat) : c < flag c := Nat.lt_log2_self

theorem base_eq (c : Nat) : base c = flag c + flag c := by
  rw [base, Nat.pow_succ, Nat.mul_two, flag]

theorem flag_lt (c : Nat) : flag c < base c := by
  rw [base_eq]
  have := flag_gt c
  omega

theorem base_pos (c : Nat) : 0 < base c :=
  Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.zero_le c) (flag_gt c)) (flag_lt c)

def Fits (b v : Vec m) := ∀ i, v i < base (b i)

theorem fits {b x : Vec m} (h : Inside b x) : Fits b x :=
  fun i => Nat.lt_of_le_of_lt (h i) (Nat.lt_trans (flag_gt _) (flag_lt _))

def encode (b x : Vec m) : List (Fin m) → Nat
  | [] => 0
  | i :: is => x i + base (b i) * encode b x is

def pack (b x : Vec m) := encode b x (List.finRange m)

theorem pack_zero (b : Vec m) : pack b zero = 0 := by
  unfold pack
  induction List.finRange m with
  | nil => rfl
  | cons i is ih => rw [encode, ih, Nat.mul_zero, Nat.add_zero]; rfl

theorem pack_add (b x y : Vec m) :
    pack b x + pack b y = pack b (fun i => x i + y i) := by
  unfold pack
  induction List.finRange m with
  | nil => rfl
  | cons i is ih =>
    simp only [encode, ← ih, Nat.mul_add]
    ac_rfl

theorem pack_twice (b x : Vec m) :
    2 * pack b x = pack b (fun i => 2 * x i) := by
  simp only [Nat.two_mul, pack_add]

private theorem head {b x : Vec m} (h : Fits b x) (i : Fin m) (is : List (Fin m)) :
    encode b x (i :: is) % base (b i) = x i := by
  rw [encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h i)]

private theorem tail {b x : Vec m} (h : Fits b x) (i : Fin m) (is : List (Fin m)) :
    encode b x (i :: is) / base (b i) = encode b x is := by
  rw [encode, Nat.add_mul_div_left _ _ (base_pos _), Nat.div_eq_of_lt (h i), Nat.zero_add]

private theorem eq_on {b x y : Vec m} (hx : Fits b x) (hy : Fits b y)
    (is : List (Fin m)) (h : encode b x is = encode b y is) :
    ∀ i ∈ is, x i = y i := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have he : x i = y i := by rw [← head hx i is, h, head hy]
    have ht : encode b x is = encode b y is := by rw [← tail hx i is, h, tail hy]
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · exact he
    · exact ih ht _ hmem

theorem pack_eq {b x y : Vec m} (hx : Fits b x) (hy : Fits b y) :
    pack b x = pack b y ↔ ∀ i, x i = y i :=
  ⟨fun h i => eq_on hx hy _ h i (List.mem_finRange i), fun h => congrArg (pack b) (funext h)⟩

theorem pack_and {b x y : Vec m} (hx : Fits b x) (hy : Fits b y) :
    pack b x &&& pack b y = pack b (fun i => x i &&& y i) := by
  have hz : Fits b (fun i => x i &&& y i) := fun i => Nat.and_lt_two_pow _ (hy i)
  unfold pack
  induction List.finRange m with
  | nil => simp [encode]
  | cons i is ih =>
    apply Nat.ext_div_mod (n := base (b i))
    · rw [tail hz, base, Nat.and_div_two_pow, ← base, tail hx, tail hy, ih]
    · rw [head hz, base, Nat.and_mod_two_pow, ← base, head hx, head hy]

/-- Recover ordinary indices at the boundaries of sparse matrix products. -/
def restore (b : Vec m) : List (Fin m) → Nat → Vector Nat m → Vector Nat m
  | [], _, a => a
  | i :: is, k, a =>
    restore b is (k / base (b i)) (a.set i.val (k % base (b i)))

private theorem restore_encode {b x : Vec m} (hx : Fits b x) (is : List (Fin m))
    (a : Vector Nat m) (ha : ∀ i : Fin m, i ∉ is → a[i.val] = x i) :
    restore b is (encode b x is) a = Vector.ofFn x := by
  induction is generalizing a with
  | nil =>
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_ofFn]
    exact ha ⟨i,hi⟩ (by simp)
  | cons i is ih =>
    rw [restore, head hx, tail hx]
    apply ih
    intro j hj
    rw [Vector.getElem_set]
    split
    · next h => rw [Fin.ext h]
    · next h => exact ha j (by simp [hj, Ne.symm (mt Fin.ext_iff.mp h)])

def unpack (b : Vec m) (k : Nat) : Vector Nat m :=
  restore b (List.finRange m) k (Vector.replicate m 0)

theorem unpack_pack {b x : Vec m} (hx : Fits b x) :
    unpack b (pack b x) = Vector.ofFn x :=
  restore_encode hx _ _ fun i hi => False.elim (hi (List.mem_finRange i))

end HookLean.Sparse.Lanes
