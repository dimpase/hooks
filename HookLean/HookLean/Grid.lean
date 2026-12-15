import HookLean.Basic

/-!
# The interpolation grid

Coordinates are multiplicities of parts and the weight of a coordinate
is the size of its part. The enumeration works one tail at a time, using
only the unused weight to select the first coordinate. No ambient cube is
enumerated. The weight-zero layer includes the empty partition.
-/

namespace HookLean.Grid

/-- Enumerate all tuples of weighted sum at most the budget. For positive
weights, each coordinate runs from zero up to its affordable maximum. -/
def box : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | w :: ws, budget =>
      (box ws budget).flatMap fun tail =>
        (List.range ((budget - wt ws tail) / w + 1)).map (· :: tail)

theorem mem_box {ws a : List Nat} {budget : Nat} (pos : ∀ w ∈ ws, 0 < w) :
    a ∈ box ws budget ↔ a.length = ws.length ∧ wt ws a ≤ budget := by
  induction ws generalizing a with
  | nil => cases a <;> simp [box, wt]
  | cons w ws ih =>
    have hw : 0 < w := pos w (by simp)
    have hws : ∀ i ∈ ws, 0 < i := fun i hi => pos i (by simp [hi])
    constructor
    · intro h
      obtain ⟨tail, ht, rest⟩ := List.mem_flatMap.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp rest
      obtain ⟨hlen, hle⟩ := (ih hws).mp ht
      simp only [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw,
        Nat.le_sub_iff_add_le hle] at hx
      exact ⟨by simp [hlen], by simpa [wt, Nat.mul_comm w x] using hx⟩
    · cases a with
      | nil => simp
      | cons x tail =>
        simp only [List.length_cons, Nat.succ.injEq, wt]
        rintro ⟨hlen, hx⟩
        have hle : wt ws tail ≤ budget := by omega
        apply List.mem_flatMap.mpr
        refine ⟨tail, (ih hws).mpr ⟨hlen, hle⟩, List.mem_map.mpr ⟨x, ?_, rfl⟩⟩
        simp only [List.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw,
          Nat.le_sub_iff_add_le hle]
        rwa [Nat.mul_comm]

theorem nodup_box (ws : List Nat) (budget : Nat) : (box ws budget).Nodup := by
  induction ws with
  | nil => simp [box]
  | cons w ws ih =>
    apply List.pairwise_flatMap.mpr
    constructor
    · intro tail _
      apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun {_ _} h e => h (List.cons.inj e).1) List.nodup_range
    · refine List.Pairwise.imp ?_ ih
      intro t u htu x hx y hy e
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact htu (List.cons.inj e).2

/-- The interpolation grid of all multiplicity vectors of weight at most n. -/
def points (n : Nat) : List (List Nat) := box (weights n) n

/-- Weight m in the grid with n coordinates. -/
def layer (n m : Nat) := (points n).filter (fun a => wt (weights n) a == m)

/-- Partition number in the multiplicity-vector model. -/
def p (m : Nat) := (layer m m).length

theorem mem_points {n : Nat} {a : List Nat} :
    a ∈ points n ↔ a.length = n ∧ wt (weights n) a ≤ n := by
  simpa [points] using (mem_box (a := a) (budget := n) (weights_pos n))

theorem mem_layer {n m : Nat} {a : List Nat} :
    a ∈ layer n m ↔ a.length = n ∧ wt (weights n) a = m ∧ m ≤ n := by
  simp only [layer, List.mem_filter, mem_points, beq_iff_eq]
  omega

theorem nodup_points (n : Nat) : (points n).Nodup := nodup_box _ _

theorem nodup_layer (n m : Nat) : (layer n m).Nodup :=
  List.Pairwise.filter _ (nodup_points n)


private theorem wt_append_one {ws a : List Nat} (h : a.length = ws.length)
    (w x : Nat) : wt (ws ++ [w]) (a ++ [x]) = wt ws a + w*x := by
  induction ws generalizing a with
  | nil => cases a <;> simp_all [wt]
  | cons w' ws ih =>
    cases a with
    | nil => simp at h
    | cons x' a =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [wt, ih h, Nat.add_assoc]

private theorem wt_snoc {a : List Nat} {n : Nat} (ha : a.length = n) (x : Nat) :
    wt (weights (n+1)) (a ++ [x]) = wt (weights n) a + (n+1)*x := by
  have hw : weights (n+1) = weights n ++ [n+1] := by
    simp [weights, List.range_succ]
  rw [hw, wt_append_one (by simpa using ha)]

/-- A weight m vector has a zero in each coordinate with index above m. -/
private theorem layer_succ {n m : Nat} (hm : m ≤ n) :
    (layer (n+1) m).length = (layer n m).length := by
  let padded := (layer n m).map (fun a => a ++ [0])
  have hnd : padded.Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} h e => h (List.append_cancel_right e)) (nodup_layer n m)
  have he : ∀ b, b ∈ layer (n+1) m ↔ b ∈ padded := by
    intro b
    constructor
    · intro hb
      obtain ⟨hlen, hwt, _⟩ := mem_layer.mp hb
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp
        (show (b.drop n).length = 1 by simp [hlen])
      have heq : b.take n ++ [x] = b := by rw [← hx, List.take_append_drop]
      have ht : (b.take n).length = n := by simp [hlen]
      have hsum := wt_snoc ht x
      rw [heq, hwt] at hsum
      have zero : x = 0 := by
        apply Classical.byContradiction
        intro h
        have := Nat.le_mul_of_pos_right (n+1) (Nat.pos_of_ne_zero h)
        omega
      subst x
      rw [Nat.mul_zero, Nat.add_zero] at hsum
      exact List.mem_map.mpr ⟨b.take n, mem_layer.mpr ⟨ht, hsum.symm, hm⟩, heq⟩
    · intro hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      obtain ⟨hlen, hwt, _⟩ := mem_layer.mp ha
      exact mem_layer.mpr ⟨by simp [hlen], by simp [wt_snoc hlen, hwt], by omega⟩
  have h : (layer (n+1) m).length = padded.length :=
    Nat.le_antisymm
      ((nodup_layer _ _).length_le_of_subset (fun {b} hb => (he b).mp hb))
      (hnd.length_le_of_subset (fun {b} hb => (he b).mpr hb))
  simpa [padded] using h

theorem length_layer {n m : Nat} (hm : m ≤ n) : (layer n m).length = p m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => rfl
  | succ k ih => exact (layer_succ (Nat.le_add_right _ _)).trans (ih (by omega))


/-- Group grid points by their weights. -/
theorem length_points (n : Nat) :
    (points n).length = ((List.range (n+1)).map p).sum := by
  let classes := (List.range (n+1)).flatMap (layer n)
  have noRep : classes.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun m _ => nodup_layer n m, List.Pairwise.imp ?_ List.nodup_range⟩
    intro r s hrs x hx y hy e
    subst y
    exact hrs ((mem_layer.mp hx).2.1.symm.trans (mem_layer.mp hy).2.1)
  have he : ∀ a, a ∈ points n ↔ a ∈ classes := by
    intro a
    constructor
    · intro ha
      have hw := (mem_points.mp ha).2
      exact List.mem_flatMap.mpr ⟨wt (weights n) a, List.mem_range.mpr
        (Nat.lt_succ_of_le hw), List.mem_filter.mpr ⟨ha, by simp⟩⟩
    · intro ha
      obtain ⟨_, _, hm⟩ := List.mem_flatMap.mp ha
      exact (List.mem_filter.mp hm).1
  have hc : (points n).length = classes.length :=
    Nat.le_antisymm
      ((nodup_points n).length_le_of_subset (fun {a} ha => (he a).mp ha))
      (noRep.length_le_of_subset (fun {a} ha => (he a).mpr ha))
  rw [hc, List.length_flatMap]
  exact congrArg List.sum (List.map_congr_left fun _ hm =>
    length_layer (Nat.le_of_lt_succ (List.mem_range.mp hm)))

private def pad (k : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => (a+k) :: as

private theorem pad_inj {k : Nat} {a b : List Nat} (h : pad k a = pad k b) : a = b := by
  cases a <;> cases b <;> simp_all [pad]

/-- Add n−m parts of size one. The larger partition has weight n, and deleting
those parts recovers the original partition in the m-th layer. -/
theorem p_le {m n : Nat} (hm : m ≤ n) : p m ≤ p n := by
  rw [← length_layer hm]
  have hsub : (layer n m).map (pad (n-m)) ⊆ layer n n := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    obtain ⟨hl, hw, _⟩ := mem_layer.mp ha
    apply mem_layer.mpr
    cases n with
    | zero => simp_all [weights, wt, pad]
    | succ n =>
      cases a with
      | nil => simp at hl
      | cons x xs =>
        have hhead : weights (n+1) = 1 :: ((List.range n).map (fun i => i+2)) := by
          simp [weights, List.range_succ_eq_map, Function.comp_def]
        rw [hhead, wt, Nat.one_mul] at hw
        simp only [hhead, pad, wt, Nat.one_mul, List.length_cons] at hl ⊢
        omega
  have hnd : ((layer n m).map (pad (n-m))).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {_ _} h e => h (pad_inj e)) (nodup_layer n m)
  simpa [p] using hnd.length_le_of_subset hsub

theorem length_points_le (n : Nat) : (points n).length ≤ (n+1) * p n := by
  have aux (l : List Nat) (hl : ∀ i ∈ l, i ≤ n) :
      (l.map p).sum ≤ l.length * p n := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have ha := p_le (hl a (by simp))
      have ht := ih (fun i hi => hl i (by simp [hi]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  rw [length_points]
  simpa using aux (List.range (n+1))
    (fun _ h => Nat.le_of_lt_succ (List.mem_range.mp h))


/-! ## Bounds for enumeration and coordinate sweeps -/

/-- The total number of parts is bounded by the weight. -/
theorem sum_le_wt {ws a : List Nat} (pos : ∀ w ∈ ws, 0 < w)
    (hl : a.length = ws.length) : a.sum ≤ wt ws a := by
  induction ws generalizing a with
  | nil => simp_all [wt]
  | cons w ws ih =>
    cases a with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hl
      rw [List.sum_cons, wt]
      exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (pos w (by simp)))
        (ih (fun i hi => pos i (by simp [hi])) hl)

theorem coord_le {a : List Nat} {n i : Nat} (ha : a ∈ points n) (hi : i ∈ a) : i ≤ n := by
  have small (l : List Nat) (h : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => simp at h
    | cons j l ih =>
      cases List.mem_cons.mp h with
      | inl h => rw [h, List.sum_cons]; omega
      | inr h => have := ih h; rw [List.sum_cons]; omega
  obtain ⟨hl, hw⟩ := mem_points.mp ha
  exact Nat.le_trans (small _ hi) (Nat.le_trans (sum_le_wt (weights_pos n) (by simpa)) hw)

private theorem wt_set_le {ws a : List Nat} {j b c : Nat}
    (hj : a[j]? = some b) (hc : c ≤ b) : wt ws (a.set j c) ≤ wt ws a := by
  induction a generalizing ws j with
  | nil => simp at hj
  | cons x a ih =>
    cases ws with
    | nil => simp [wt]
    | cons w ws =>
      cases j with
      | zero =>
        simp at hj
        subst x
        rw [List.set_cons_zero, wt, wt]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _
      | succ j =>
        rw [List.set_cons_succ, wt, wt]
        exact Nat.add_le_add_left (ih (by simpa using hj)) _

/-- Every grid point needed by a forward difference in a single coordinate
belongs to the same grid. The coordinate index j is zero based. -/
theorem set_mem_points {n j b c : Nat} {a : List Nat} (ha : a ∈ points n)
    (hj : a[j]? = some b) (hc : c ≤ b) : a.set j c ∈ points n := by
  obtain ⟨hl, hw⟩ := mem_points.mp ha
  exact mem_points.mpr ⟨by simpa, Nat.le_trans (wt_set_le hj hc) hw⟩

/-- Total number of tuples enumerated by all calls to box, including
partial tuples at the recursive levels and the empty tuple. -/
def tupleCount : List Nat → Nat → Nat
  | [], _ => 1
  | w :: ws, budget => (box (w :: ws) budget).length + tupleCount ws budget

theorem tupleCount_le (ws : List Nat) (budget : Nat) :
    tupleCount ws budget ≤ (ws.length + 1) * (box ws budget).length := by
  induction ws with
  | nil => simp [tupleCount, box]
  | cons w ws ih =>
    have hlen : (box ws budget).length ≤ (box (w :: ws) budget).length := by
      have hd : ((box ws budget).map (0 :: ·)).Nodup := by
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun {_ _} h e => h (List.cons.inj e).2) (nodup_box ws budget)
      have hs : (box ws budget).map (0 :: ·) ⊆ box (w :: ws) budget := by
        intro a ha
        obtain ⟨tail, ht, rfl⟩ := List.mem_map.mp ha
        exact List.mem_flatMap.mpr ⟨tail, ht, List.mem_map.mpr ⟨0, by simp, rfl⟩⟩
      simpa using hd.length_le_of_subset hs
    have := Nat.le_trans ih (Nat.mul_le_mul_left (ws.length+1) hlen)
    rw [tupleCount, List.length_cons, Nat.succ_mul]
    omega

theorem tupleCount_grid (n : Nat) :
    tupleCount (weights n) n ≤ (n+1)*((n+1)*p n) := by
  have h := tupleCount_le (weights n) n
  rw [weights_length] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (length_points_le n))

end HookLean.Grid

