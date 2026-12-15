import HookLean.SparseDigits

/-!
# Sparse matrices with carry vectors as indices

A column is stored at its incoming carry. To apply a matrix, scale
each required column by the weight of its input and accumulate its
entries in the output map. Matrix composition only reads the columns
named by keys of the preceding block.
-/

namespace HookLean.Sparse
open Carry Std

variable {m : Nat}

abbrev Matrix (m : Nat) := HashMap (Key m) (States m)

def unit (x : Key m) : States m := (∅ : States m).insert x 1

def basis (x : Key m) : Table m := value (unit x)

theorem basis_value (x : Key m) (w : Vec m) :
    basis x w = if x = Vector.ofFn w then 1 else 0 := by
  simp only [basis, unit, value, HashMap.getD_insert, HashMap.getD_empty, beq_iff_eq]

def weighted (xs : List (Key m × Int)) (F : Key m → Table m) : Table m :=
  fun w => (xs.map fun p => p.2 * F p.1 w).sum

private theorem copy_keys (xs : List (Key m × Int)) (D : States m) (w : Vec m) :
    value (xs.foldl (fun d p => send some 1 d p.1 p.2) D) w =
      value D w + weighted xs basis w := by
  induction xs generalizing D with
  | nil => simp [weighted]
  | cons p xs ih =>
    rw [List.foldl_cons, ih]
    simp only [value, send, get_put, Int.one_mul, weighted, List.map_cons,
      List.sum_cons, basis_value, beq_iff_eq, Int.add_assoc]
    split <;> simp

theorem weighted_basis (T : States m) : weighted T.toList basis = value T := by
  funext w
  have he := transport_hit some 1 T ∅ (Vector.ofFn w) (Vector.ofFn w)
    (fun _ => Option.some.injEq .. |>.to_iff)
  have h := copy_keys T.toList ∅ w
  unfold transport at he
  rw [HashMap.fold_eq_foldl_toList] at he
  simp only [value, he, HashMap.getD_empty, Int.zero_add, Int.one_mul] at h
  exact h.symm

def column (M : Matrix m) (x : Key m) : States m := M.getD x ∅

/-- Extend the output with a scaled copy of one column. -/
def scaled (M : Matrix m) (D : States m) (x : Key m) (v : Int) :=
  transport some v (column M x) D

def action (M : Matrix m) (T : States m) : States m := T.fold (scaled M) ∅

theorem scaled_value (M : Matrix m) (D : States m) (x : Key m) (v : Int) (w : Vec m) :
    value (scaled M D x v) w = value D w + v * value (column M x) w := by
  exact transport_hit some v (column M x) D _ _ (fun _ => Option.some.injEq .. |>.to_iff)

private theorem action_keys (M : Matrix m) (xs : List (Key m × Int)) (D : States m) (w : Vec m) :
    value (xs.foldl (fun d p => scaled M d p.1 p.2) D) w =
      value D w + weighted xs (fun x => value (column M x)) w := by
  induction xs generalizing D with
  | nil => simp [weighted]
  | cons p xs ih =>
    rw [List.foldl_cons, ih, scaled_value]
    simp only [weighted, List.map_cons, List.sum_cons, Int.add_assoc]

theorem action_value (M : Matrix m) (T : States m) (w : Vec m) :
    value (action M T) w = weighted T.toList (fun x => value (column M x)) w := by
  rw [action, HashMap.fold_eq_foldl_toList, action_keys]
  simp only [value, HashMap.getD_empty, Int.zero_add]

/-- Assemble each distinct requested column once. -/
def build (xs : List (Key m)) (f : Key m → States m) : Matrix m :=
  (HashMap.unitOfList xs).map fun x _ => f x

theorem build_get {xs : List (Key m)} {x : Key m} (hx : x ∈ xs) (f : Key m → States m) :
    (build xs f)[x]? = some (f x) := by
  simp [build, hx]

def outputs (M : Matrix m) := M.toList.flatMap fun p => p.2.keys

theorem output_mem {M : Matrix m} {x : Key m} {T : States m} (h : M[x]? = some T)
    {p : Key m × Int} (hp : p ∈ T.toList) : p.1 ∈ outputs M := by
  apply List.mem_flatMap.mpr
  refine ⟨(x,T),HashMap.mem_toList_iff_getElem?_eq_some.mpr h, HashMap.mem_keys.mpr ?_⟩
  have he : T[p.1]? = some p.2 := HashMap.mem_toList_iff_getElem?_eq_some.mp hp
  exact (HashMap.getElem?_eq_some_iff.mp he).choose

/-- Time order. The second matrix acts on the outputs of the first. -/
def compose (M N : Matrix m) := M.map fun _ T => action N T

theorem compose_get {M : Matrix m} {x : Key m} {T : States m} (h : M[x]? = some T)
    (N : Matrix m) : (compose M N)[x]? = some (action N T) := by
  simp only [compose, HashMap.getElem?_map, h, Option.map_some]

end HookLean.Sparse
