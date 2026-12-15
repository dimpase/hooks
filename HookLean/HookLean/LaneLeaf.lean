import HookLean.LaneClose
import HookLean.SparseMatrix

/-!
# Packed updates inside a sparse digit matrix

Matrix columns retain ordinary carry vectors at their boundaries.
Each leaf chooses its own width from the incoming vectors, the active
row sums and the residual target. Thus a large target does not force
a wide key when the incoming carries are small.
-/

namespace HookLean.Sparse.Lanes
open Carry Std

variable {m : Nat} {b w : Vec m}

def vectors (T : States b) : Sparse.States m :=
  transport (fun k => some (unpack b k.val)) 1 T ∅

theorem vectors_value (T : States b) (hw : Inside b w) :
    value (vectors T) w = T.getD (key w hw) 0 := by
  unfold value vectors
  rw [transport_hit _ _ _ _ _ (key w hw), HashMap.getD_empty, Int.one_mul, Int.zero_add]
  intro k
  obtain ⟨x,hx,rfl⟩ := represent k
  change some (unpack b (pack b x)) = some (Vector.ofFn w) ↔ _
  rw [unpack_pack (fits hx), Option.some.injEq, ofFn_eq, key_eq]

theorem vectors_miss (T : States b) (hw : ¬ Inside b w) : value (vectors T) w = 0 := by
  unfold value vectors
  rw [transport_miss, HashMap.getD_empty]
  intro k
  obtain ⟨x,hx,rfl⟩ := represent k
  change some (unpack b (pack b x)) ≠ some (Vector.ofFn w)
  rw [unpack_pack (fits hx)]
  intro he
  have h := ofFn_eq _ _ |>.mp (Option.some.inj he)
  exact hw fun i => (h i) ▸ hx i

def seed (b : Vec m) (x : Sparse.Key m) : States b :=
  if hx : ∀ i : Fin m, x[i.val] ≤ b i then
    (∅ : States b).insert (key x.get hx) 1
  else ∅

theorem seed_agrees (b : Vec m) (x : Sparse.Key m) :
    Agrees b (seed b x) (basis x) := by
  intro w hw hb
  simp only [basis_value, Sparse.key_eq, seed]
  split
  · simp only [HashMap.getD_insert, HashMap.getD_empty, beq_iff_eq]
    split
    · next h => exact (ite_eq_left ((key_eq).mp h)).symm
    · next h => exact (ite_eq_right (fun he => h (key_eq.mpr he))).symm
  · next hx =>
    rw [HashMap.getD_empty]
    exact (ite_eq_right (fun he => hx (fun i => Nat.le_trans (Nat.le_of_eq (he i)) (hw i)))).symm

def largest (xs : List (Sparse.Key m)) (i : Fin m) : Nat :=
  (xs.map fun x => x[i.val]).foldr max 0

theorem le_largest {xs : List (Sparse.Key m)} {x : Sparse.Key m} (hx : x ∈ xs) (i : Fin m) :
    x[i.val] ≤ largest xs i := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    change x[i.val] ≤ max y[i.val] (largest ys i)
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

def ceiling (A : List (Column m)) (c : Vec m) (xs : List (Sparse.Key m)) : Vector Nat m :=
  Vector.ofFn fun i => min (c i) (largest xs i + rowSum A i)

theorem ceiling_support {A : List (Column m)} {c : Vec m} {x : Sparse.Key m}
    {xs : List (Sparse.Key m)} (hx : x ∈ xs) (hw : Inside c w)
    (h : scan 1 A (basis x) w ≠ 0) : Inside (ceiling A c xs).get w := by
  rw [ceiling, materialize]
  intro i
  refine Nat.le_min.mpr ⟨hw i, ?_⟩
  have := le_largest hx i
  have hs (y : Vec m) (hy : basis x y ≠ 0) : y i < x[i.val] + 1 := by
    simp only [basis_value, Sparse.key_eq] at hy
    split at hy
    · next he => rw [he i]; omega
    · contradiction
  have := scan_support (basis x) i _ hs A w h
  omega

theorem self_inside (c : Vec m) : Inside c c := fun _ => Nat.le_refl _

/-- All incoming vectors for a digit matrix use the same instructions. -/
structure Batch (m : Nat) where
  z : Vector Nat m
  ops : List (Instruction z.get)
  d : Nat
  choose : Selection z.get

def batch (A : List (Column m)) (t : Vec m) (j : Nat) (xs : List (Sparse.Key m)) : Batch m :=
  let vs := active A j
  let z := ceiling vs (residual t j) xs
  ⟨z, program (self_inside z.get) vs zero, digitWord z.get t j, selection z.get t j⟩

def leaf (p : Batch m) (x : Sparse.Key m) : Sparse.States m :=
  let T := seed p.z.get x
  let U := columns p.ops p.d T
  vectors (transport (halve p.choose) 1 U ∅)

theorem leaf_agrees (A : List (Column m)) (t : Vec m) (j : Nat)
    {xs : List (Sparse.Key m)} {x : Sparse.Key m} (hx : x ∈ xs) :
    Sparse.Agrees (residual t (j+1)) (leaf (batch A t j xs) x)
      (fun w => scan 1 (active A j) (basis x) (pick t j w)) := by
  intro w hw
  let vs := active A j
  let z := ceiling vs (residual t j) xs
  let U := columns (program (self_inside z.get) vs zero) (digitWord z.get t j) (seed z.get x)
  change value (vectors (extract t j U)) w = scan 1 vs (basis x) (pick t j w)
  by_cases hp : Inside z.get (pick t j w)
  · have hb : Inside z.get w := by
      intro i
      have := hp i
      unfold pick at this
      omega
    rw [vectors_value _ hb, extract_value _ _ _ _ hb hp]
    exact columns_agree (self_inside z.get) t j vs zero (seed_agrees _ _) _
      hp (pick_needed _ _ _ _) _
  · have he : scan 1 vs (basis x) (pick t j w) = 0 :=
      Classical.byContradiction (fun hn => hp (ceiling_support hx (pick_inside hw) hn))
    rw [he]
    by_cases hb : Inside z.get w
    · rw [vectors_value _ hb, extract_miss _ _ _ _ hb hp]
    · exact vectors_miss _ hb

end HookLean.Sparse.Lanes
