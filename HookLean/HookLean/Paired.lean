import HookLean.Carry
import HookLean.Univariate

/-!
# Paired equations and the signed array sum

An axis is an ordered list of arm and leg pairs (pᵢ, qᵢ). For a single
contribution, the leg permutation has already been applied. The final sum
generates these permuted axes by insertion. A row pair gives a total
equation and a cap equation. As in (3.4), the latter has one slack variable.
This module implements the map from these data to the signed bit count.
It does not assume or assert the character identity (3.3).
-/

namespace HookLean.Paired
open HookLean.Carry

abbrev Axis := List (Nat × Nat)
abbrev Pattern := Bool × Bool × Bool

/-- A true flag selects the even plane (paper indices start at one). -/
def patterns : List Pattern :=
  [(false,false,false), (false,false,true), (false,true,false), (false,true,true),
   (true,false,false), (true,false,true), (true,true,false), (true,true,true)]

def marked (s : Pattern) := (s.1 ^^ s.2.1) ^^ s.2.2

def evenCount (s : Pattern) := s.1.toNat + s.2.1.toNat + s.2.2.toNat

theorem cell_parity (s : Pattern) (x : Nat) :
    (-1 : Int) ^ (evenCount s * x) = (-1 : Int) ^ ((marked s).toNat * x) := by
  rw [Int.pow_mul, Int.pow_mul]
  obtain ⟨a,b,c⟩ := s
  cases a <;> cases b <;> cases c <;> rfl

/-- Variable sign in Lemma 3.2. A cell contributes to one plane sum
for every even index. Only cells with an odd number of even indices
contribute to the parity of the sum. Slacks are absent on both sides. -/
theorem parity (xs : List (Pattern × Nat)) :
    (-1 : Int) ^ (xs.map (fun x => evenCount x.1 * x.2)).sum =
    (-1 : Int) ^ (xs.map (fun x => (marked x.1).toNat * x.2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.pow_add, ih, cell_parity]

def pairs {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map (fun y => (x,y))

theorem pairs_length {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  unfold pairs
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.flatMap_cons, List.length_append, List.length_map,
        ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Number row pairs consecutively over the three axes, starting at zero. -/
def blocks (d e f : Nat) : List (Nat × Nat × Nat) :=
  pairs (List.range d) (pairs ((List.range e).map (d + ·)) ((List.range f).map (d + e + ·)))

theorem blocks_length (d e f : Nat) : (blocks d e f).length = d * e * f := by
  simp only [blocks, pairs_length, List.length_map, List.length_range, Nat.mul_assoc]

def hits (r i : Nat) (evenPlane : Bool) : Bool :=
  r == 2*i || (evenPlane && r == 2*i+1)

def cell (m : Nat) (t : Nat × Nat × Nat) (s : Pattern) : Column m :=
  ⟨fun r => (hits r.val t.1 s.1 || hits r.val t.2.1 s.2.1 ||
    hits r.val t.2.2 s.2.2).toNat, marked s⟩

def slack (m i : Nat) : Column m := ⟨fun r => (r.val == 2*i+1).toNat, false⟩

/-- First one column per array cell, then one slack per diagonal box. -/
def system (d e f : Nat) : List (Column (2*(d+e+f))) :=
  ((pairs (blocks d e f) patterns).map fun x => cell _ x.1 x.2) ++
  (List.range (d+e+f)).map (slack _)

theorem system_length (d e f : Nat) : (system d e f).length = 8*d*e*f + d+e+f := by
  simp only [system, List.length_append, List.length_map, List.length_range,
    pairs_length, blocks_length, show patterns.length = 8 by rfl]
  rw [Nat.mul_comm _ 8, Nat.mul_assoc 8, Nat.mul_assoc 8, Nat.mul_assoc d]
  omega

theorem binary_coeff (d e f : Nat) (v : Column (2*(d+e+f))) (hv : v ∈ system d e f)
    (r : Fin (2*(d+e+f))) : v.coeff r ≤ 1 := by
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  rcases List.mem_append.mp hv with hm | hm <;>
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm <;> apply h

/-- Number of sign cells, excluding slacks. -/
theorem marked_count (d e f : Nat) :
    ((system d e f).filter Column.marked).length = 4*d*e*f := by
  have h (xs : List (Nat × Nat × Nat)) :
      (((pairs xs patterns).map fun x => cell (2*(d+e+f)) x.1 x.2).filter
        Column.marked).length = 4 * xs.length := by
    unfold pairs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons, List.map_append, List.filter_append, List.length_append,
        ih, List.length_cons, Nat.mul_succ, Nat.add_comm]
      rfl
  have hs (is : List Nat) :
      ((is.map (slack (2*(d+e+f)))).filter Column.marked) = [] := by
    induction is with
    | nil => rfl
    | cons i is ih => exact ih
  rw [system, List.filter_append, hs, List.append_nil, h, blocks_length,
    Nat.mul_assoc 4, Nat.mul_assoc 4, Nat.mul_assoc d]

def rhs (a b c : Axis) : Vec (2*(a.length+b.length+c.length)) := fun i =>
  let x := (a ++ b ++ c).getD (i.val / 2) (0,0)
  if i.val % 2 = 0 then x.1+x.2+1 else x.2

/-- Total size, invariant under permuting the leg coordinates. -/
def size (a : Axis) : Nat := (a.map (fun x => x.1+x.2+1)).sum

private theorem member_le (a : Axis) (x : Nat × Nat) (h : x ∈ a) :
    x.1+x.2+1 ≤ size a := by
  unfold size
  induction a with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · specialize ih h; omega

theorem rhs_le (a b c : Axis) (n : Nat) (ha : size a = n) (hb : size b = n)
    (hc : size c = n) (i : Fin (2*(a.length+b.length+c.length))) : rhs a b c i ≤ n := by
  have h : i.val / 2 < (a ++ b ++ c).length := by
    simp only [List.length_append]
    omega
  let x := (a ++ b ++ c).getD (i.val / 2) (0,0)
  have hx : x ∈ a ++ b ++ c := by
    simp only [x, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
    exact List.getElem_mem h
  have ht : x.1+x.2+1 ≤ n := by
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact ha ▸ member_le a x hx
    · exact hb ▸ member_le b x hx
    · exact hc ▸ member_le c x hx
  change (if i.val % 2 = 0 then x.1+x.2+1 else x.2) ≤ n
  split <;> omega

/-- The parity of the outer leg sum in (3.5). -/
def phase (a b c : Axis) : Int := (-1 : Int) ^ ((a ++ b ++ c).map Prod.snd).sum

/-- The contribution for fixed permutations before their determinant signs. -/
def contribution (a b c : Axis) (n : Nat) : Int :=
  phase a b c * table (system a.length b.length c.length) (rhs a b c) (n.log2+1) zero

theorem contribution_correct (a b c : Axis) (n : Nat) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    contribution a b c n = phase a b c *
      histogram (assignments (system a.length b.length c.length) (n.log2+1)) (rhs a b c) := by
  have hl : n < 2^(n.log2+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  unfold contribution
  rw [exact_count _ _ _ (fun i => Nat.lt_of_le_of_lt (rhs_le a b c n ha hb hc i) hl)]

/-! ## A hook in the last position -/

abbrev hook (n t : Nat) : Axis := [(n-1-t,t)]

theorem size_hook {t n : Nat} (ht : t < n) : size (hook n t) = n := by
  simp only [size, hook, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

def lastRow (a b : Axis) : Fin (2*(a.length+b.length+1)) :=
  ⟨2*(a.length+b.length)+1, by omega⟩

/-- Only the cap on the last even plane changes when the leg length changes. -/
theorem hook_rhs (a b : Axis) {n t : Nat} (ht : t < n) :
    rhs a b (hook n t) = leg (rhs a b (hook n 0)) (lastRow a b) t := by
  funext (i : Fin (2*(a.length+b.length+1)))
  have hi : i.val < 2*(a.length+b.length+1) := i.isLt
  have hr : i = lastRow a b ↔ i.val = 2*(a.length+b.length)+1 := Fin.ext_iff
  by_cases h : i.val / 2 < (a++b).length
  · have hl := h
    rw [List.length_append] at hl
    have hne : i ≠ lastRow a b := by omega
    simp only [leg, hne, ↓reduceIte, rhs, List.getD_eq_getElem?_getD,
      List.getElem?_append_left h]
  · have hu : (a++b).length = i.val / 2 := by
      rw [List.length_append] at *
      omega
    simp only [leg, hr, rhs, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq hu), hu, Nat.sub_self, hook,
      List.getElem?_cons_zero, Option.getD_some]
    rw [List.length_append] at hu
    split <;> split <;> omega

/-- Shared parent tables produce all leg lengths.  Multiply by the external
phase for each leg after computing the list of signed counts. -/
def hooks (a b : Axis) (n : Nat) : List Int :=
  List.zipWith (fun t v => phase a b (hook n t) * v) (List.range n)
    (allLegs (system a.length b.length 1) (rhs a b (hook n 0))
      (lastRow a b) (n.log2+1) n)

theorem hooks_correct (a b : Axis) (n : Nat) (hn : n ≠ 0) (ha : size a = n)
    (hb : size b = n) :
    hooks a b n = (List.range n).map (fun t => contribution a b (hook n t) n) := by
  have hl : n < 2^(n.log2+1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
  have hc : size (hook n 0) = n := size_hook (by omega)
  have h := fun i => Nat.lt_of_le_of_lt (rhs_le a b _ n ha hb hc i) hl
  rw [hooks, allLegs_correct (system a.length b.length 1) _ (lastRow a b) _ _ h (Nat.le_of_lt hl), List.zipWith_map_right,
    List.zipWith_self]
  apply List.map_congr_left
  intro t ht
  have htn := List.mem_range.mp ht
  rw [contribution_correct a b _ n hn ha hb (size_hook htn), hook_rhs a b htn]
  rfl

/-! ## Summing the signed permutation terms -/

/-- Insert the first leg in every possible position. The integer records
the number of adjacent transpositions, carried along from the tail. -/
def place (x k : Nat) : List Nat → List (Nat × List Nat)
  | [] => [(k,[x])]
  | y::ys => (k,x::y::ys) :: (place x (k+1) ys).map (fun u => (u.1,y::u.2))

def orders : List Nat → List (Nat × List Nat)
  | [] => [(0,[])]
  | x::xs => (orders xs).flatMap fun u => place x u.1 u.2

theorem placed {x k : Nat} {xs : List Nat} {u : Nat × List Nat}
    (h : u ∈ place x k xs) : u.2.Perm (x::xs) := by
  induction xs generalizing u k with
  | nil =>
    simp only [place, List.mem_singleton] at h
    rw [h]
  | cons y ys ih =>
    rw [place] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.Perm.refl _
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact (List.Perm.cons y (ih hv)).trans (List.Perm.swap x y ys)

theorem ordered {xs : List Nat} {u : Nat × List Nat} (h : u ∈ orders xs) :
    u.2.Perm xs := by
  induction xs generalizing u with
  | nil =>
    simp only [orders, List.mem_singleton] at h
    rw [h]
  | cons x xs ih =>
    rw [orders] at h
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp h
    exact (placed hu).trans (List.Perm.cons _ (ih hv))

theorem place_length (x k : Nat) (xs : List Nat) :
    (place x k xs).length = xs.length + 1 := by
  induction xs generalizing k with
  | nil => rfl
  | cons y ys ih => simp only [place, List.length_cons, List.length_map, ih]

theorem orders_length (xs : List Nat) : (orders xs).length = fact xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have heq : ((orders xs).map fun u => (place x u.1 u.2).length) =
        (orders xs).map (fun _ => xs.length + 1) := by
      apply List.map_congr_left
      intro u hu
      rw [place_length, (ordered hu).length_eq]
    rw [orders, List.length_flatMap, heq, List.map_const', List.sum_replicate_nat,
      ih, List.length_cons, fact, Nat.mul_comm]

/-- A plan consists of the number of swaps and the newly paired axis. -/
def plans (a : Axis) : List (Nat × Axis) :=
  (orders (a.map Prod.snd)).map (fun u => (u.1, (a.map Prod.fst).zip u.2))

theorem plans_length (a : Axis) : (plans a).length = fact a.length := by
  rw [plans, List.length_map, orders_length, List.length_map]

private theorem zip_size (xs ys : List Nat) (h : xs.length = ys.length) :
    size (xs.zip ys) = xs.sum + ys.sum + xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      specialize ih ys h
      unfold size at *
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
      omega

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem plan_size {a : Axis} {p : Nat × Axis} (hp : p ∈ plans a) :
    size p.2 = size a := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
  have h := ordered hu
  have hl : (a.map Prod.fst).length = u.2.length := by simp [h.length_eq]
  have hz : (a.map Prod.fst).zip (a.map Prod.snd) = a := by
    clear hl h hu hp
    induction a with
    | nil => rfl
    | cons x xs ih => simp [ih]
  change size ((a.map Prod.fst).zip u.2) = _
  rw [zip_size _ _ hl, perm_sum h, ← zip_size _ _ (by simp : (a.map Prod.fst).length =
    (a.map Prod.snd).length), hz]

/-- Sum all permutation triples with determinant signs. This is an
evaluator for the signed formula, separate from its representation-theoretic
interpretation. -/
def sumPlans (a b c : Axis) (F : Axis → Axis → Axis → Int) : Int :=
  ((pairs (plans a) (pairs (plans b) (plans c))).map fun p =>
    (-1 : Int) ^ (p.1.1 + p.2.1.1 + p.2.2.1) * F p.1.2 p.2.1.2 p.2.2.2).sum

theorem triple_count (a b c : Axis) :
    (pairs (plans a) (pairs (plans b) (plans c))).length =
      fact a.length * fact b.length * fact c.length := by
  simp only [pairs_length, plans_length, Nat.mul_assoc]

def signedFormula (a b c : Axis) (n : Nat) : Int :=
  sumPlans a b c (fun x y z => contribution x y z n)

private theorem mem_pairs {α β : Type} {xs : List α} {ys : List β} {p : α × β}
    (hp : p ∈ pairs xs ys) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hp
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  exact ⟨hx,hy⟩

theorem signedFormula_correct (a b c : Axis) (n : Nat) (hn : n ≠ 0)
    (ha : size a = n) (hb : size b = n) (hc : size c = n) :
    signedFormula a b c n = sumPlans a b c (fun x y z => phase x y z *
      histogram (assignments (system x.length y.length z.length) (n.log2+1)) (rhs x y z)) := by
  unfold signedFormula sumPlans
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  obtain ⟨hx,hyz⟩ := mem_pairs hp
  obtain ⟨hy,hz⟩ := mem_pairs hyz
  dsimp only
  rw [contribution_correct _ _ _ n hn ((plan_size hx).trans ha)
    ((plan_size hy).trans hb) ((plan_size hz).trans hc)]

/-- Three one-box diagrams give one allowed array. -/
example : contribution [(0,0)] [(0,0)] [(0,0)] 1 = 1 := by decide

example : contribution [(1,0)] [(1,0)] [(0,1)] 2 = 0 := by decide
example : contribution [(1,0)] [(0,1)] [(0,1)] 2 = 1 := by decide

/- The example on page 3, evaluated by the paired system. All three axes
have rank one, hence the identity permutations are the only choices. -/
set_option maxHeartbeats 2000000 in
example : hooks [(1,1)] [(1,1)] 3 = [1,1,1] := by decide +kernel

/- Rank two against two rank-one diagrams. The two permutations of the legs
for (2,2) have opposite signs. The signed sum for (2,2),(3,1),(3,1) is one. -/
example : plans [(1,1),(0,0)] = [(0,[(1,1),(0,0)]),(1,[(1,0),(0,1)])] := by decide

set_option maxHeartbeats 2000000 in
example : signedFormula [(1,1),(0,0)] [(2,1)] [(2,1)] 4 = 1 := by decide +kernel

end HookLean.Paired
