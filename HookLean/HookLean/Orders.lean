import HookLean.Paired

/-!
# The signed determinant permutations in the array algorithm

Legs in Frobenius coordinates are strictly decreasing. Relative to that order
an inversion is a pair of positions whose earlier leg is smaller. The insertion
routine enumerates each permuted leg list once, and records exactly this count.
-/

namespace HookLean.Paired

/-- Number of inversions relative to decreasing order. -/
def inversions : List Nat → Nat
  | [] => 0
  | x :: xs => xs.countP (fun t => x < t) + inversions xs

private theorem place_inversions {x k : Nat} {xs : List Nat} {u : Nat × List Nat}
    (h : ∀ y ∈ xs, y < x) (hu : u ∈ place x k xs) :
    u.1 + inversions xs = k + inversions u.2 := by
  induction xs generalizing k u with
  | nil =>
    simp only [place, List.mem_singleton] at hu
    subst u
    simp [inversions]
  | cons y ys ih =>
    have hy : y < x := h y (by simp)
    have ht : ∀ z ∈ ys, z < x := fun z hz => h z (List.mem_cons_of_mem y hz)
    rw [place] at hu
    rcases List.mem_cons.mp hu with he | hu
    · subst u
      have hz : (y::ys).countP (fun t => x < t) = 0 := by
        apply List.countP_eq_zero.mpr
        intro z hz
        simp only [decide_eq_true_eq]
        exact Nat.not_lt_of_ge (Nat.le_of_lt (h z hz))
      change k + inversions (y::ys) = k + inversions (x::y::ys)
      change k + inversions (y::ys) = k + ((y::ys).countP (fun t => x < t) + inversions (y::ys))
      rw [hz, Nat.zero_add]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      have hs := ih ht hv
      have hp := (placed hv).countP_eq (fun t => y < t)
      simp only [List.countP_cons, hy, decide_true, ↓reduceIte] at hp
      simp only [inversions]
      omega

theorem order_inversions {xs : List Nat} (h : xs.Pairwise (· > ·))
    {u : Nat × List Nat} (hu : u ∈ orders xs) :
    u.1 = inversions u.2 := by
  induction xs generalizing u with
  | nil =>
    simp only [orders, List.mem_singleton] at hu
    subst u
    rfl
  | cons x xs ih =>
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp h
    rw [orders] at hu
    obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hu
    have hi := ih ht hv
    have hp := place_inversions (fun y hy => hh y ((ordered hv).mem_iff.mp hy)) hu
    omega

private theorem place_split (x k : Nat) (ys zs : List Nat) :
    (k + ys.length, ys ++ x :: zs) ∈ place x k (ys ++ zs) := by
  induction ys generalizing k with
  | nil => cases zs <;> simp [place]
  | cons y ys ih =>
    simp only [List.cons_append, place]
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨_, ih (k+1), ?_⟩
    simp only [List.length_cons]
    congr 1
    omega

/-- Projection onto the second component lists all permutations, even if
repetitions are allowed in the input. -/
theorem mem_orders_iff {xs ys : List Nat} :
    ys ∈ (orders xs).map Prod.snd ↔ ys.Perm xs := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ordered hu
  · intro h
    induction xs generalizing ys with
    | nil =>
      have hl : ys = [] := List.length_eq_zero_iff.mp h.length_eq
      simp [hl, orders]
    | cons x xs ih =>
      have hx : x ∈ ys := h.mem_iff.mpr (by simp)
      obtain ⟨p,s,rfl⟩ := List.mem_iff_append.mp hx
      have ht : (p ++ s).Perm xs := (List.perm_middle.symm.trans h).cons_inv
      obtain ⟨v,hv,eq⟩ := List.mem_map.mp (ih ht)
      rw [orders]
      apply List.mem_map.mpr
      refine ⟨(v.1+p.length,p++x::s), ?_, rfl⟩
      exact List.mem_flatMap.mpr ⟨v, hv, by rw [eq]; exact place_split _ _ _ _⟩

/-- Exact sign exponent for every order, with no extraneous orders. -/
theorem mem_orders_signed {xs : List Nat} (h : xs.Pairwise (· > ·))
    (k : Nat) (ys : List Nat) :
    (k, ys) ∈ orders xs ↔ ys.Perm xs ∧ k = inversions ys := by
  constructor
  · intro hu
    exact ⟨ordered hu, order_inversions h hu⟩
  · rintro ⟨hp, rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (mem_orders_iff.mpr hp)
    rw [← order_inversions h hu]
    exact hu


/-! ## No repeated output when the legs are distinct -/

private theorem place_erase {x k : Nat} {xs : List Nat} {ys : List Nat}
    (hx : x ∉ xs) (hy : ys ∈ (place x k xs).map Prod.snd) : ys.erase x = xs := by
  induction xs generalizing ys k with
  | nil =>
    simp only [place, List.map_cons, List.map_nil, List.mem_singleton] at hy
    rw [hy, List.erase_cons_head]
  | cons z zs ih =>
    have hne : z ≠ x := fun e => hx (by simp [e])
    have htail : x ∉ zs := fun hm => hx (List.mem_cons_of_mem z hm)
    rw [place, List.map_cons] at hy
    rcases List.mem_cons.mp hy with he | hy
    · rw [he, List.erase_cons_head]
    · rw [List.map_map] at hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      change (z::v.2).erase x = z :: zs
      rw [List.erase_cons_tail (by simpa using hne), ih htail (List.mem_map_of_mem hv)]

private theorem place_nodup {x : Nat} (k : Nat) {xs : List Nat} (hx : x ∉ xs) :
    ((place x k xs).map Prod.snd).Nodup := by
  induction xs generalizing k with
  | nil => simp [place]
  | cons z zs ih =>
    have hne : z ≠ x := fun e => hx (by simp [e])
    have htail : x ∉ zs := fun hm => hx (List.mem_cons_of_mem z hm)
    rw [place, List.map_cons, List.nodup_cons, List.map_map]
    constructor
    · intro he
      obtain ⟨v,_,h⟩ := List.mem_map.mp he
      exact hne (List.cons.inj h).1
    · have hp := ih (k+1) htail
      generalize place x (k+1) zs = vs at hp ⊢
      clear ih
      induction vs with
      | nil => simp
      | cons v vs ih =>
        rw [List.map_cons, List.nodup_cons] at hp ⊢
        refine ⟨?_, ih hp.2⟩
        intro he
        obtain ⟨u,hu,h⟩ := List.mem_map.mp he
        exact hp.1 (List.mem_map.mpr ⟨u,hu,(List.cons.inj h).2⟩)

private theorem flat_nodup {x : Nat} (vs : List (Nat × List Nat))
    (hv : (vs.map Prod.snd).Nodup) (hx : ∀ v ∈ vs, x ∉ v.2) :
    ((vs.flatMap (fun u => place x u.1 u.2)).map Prod.snd).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons, List.nodup_cons] at hv
    rw [List.flatMap_cons, List.map_append, List.nodup_append]
    have hh := hx v (by simp)
    have ht := fun u hu => hx u (List.mem_cons_of_mem v hu)
    refine ⟨place_nodup _ hh, ih hv.2 ht, ?_⟩
    rintro ys hy _ hz rfl
    rw [List.map_flatMap] at hz
    obtain ⟨u,hu,hz⟩ := List.mem_flatMap.mp hz
    have he : u.2 = v.2 := (place_erase (ht u hu) hz).symm.trans (place_erase hh hy)
    exact hv.1 (List.mem_map.mpr ⟨u,hu,he⟩)

/-- Every distinct permuted leg list occurs exactly once. -/
theorem orders_nodup {xs : List Nat} (h : xs.Nodup) :
    ((orders xs).map Prod.snd).Nodup := by
  induction xs with
  | nil => simp [orders]
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [orders]
    exact flat_nodup _ (ih h.2) (fun _ hu hx => h.1 ((ordered hu).mem_iff.mp hx))


/-! ## Recovering the paired axes -/

/-- A signed plan has the original arms, a permutation of the legs, and
the corresponding determinant exponent. All such plans are generated. -/
theorem mem_plans_signed {a : Axis} (h : (a.map Prod.snd).Pairwise (· > ·))
    (k : Nat) (b : Axis) :
    (k,b) ∈ plans a ↔ b.map Prod.fst = a.map Prod.fst ∧
      (b.map Prod.snd).Perm (a.map Prod.snd) ∧ k = inversions (b.map Prod.snd) := by
  constructor
  · intro hp
    obtain ⟨⟨j,ys⟩,hu,e⟩ := List.mem_map.mp hp
    obtain ⟨hp₁,hs⟩ := (mem_orders_signed h j ys).mp hu
    have hl : (a.map Prod.fst).length = ys.length := by simp [hp₁.length_eq]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    simp only [List.map_fst_zip (Nat.le_of_eq hl), List.map_snd_zip (Nat.le_of_eq hl.symm)]
    exact ⟨trivial,hp₁,hs⟩
  · rintro ⟨ha,hp,hs⟩
    apply List.mem_map.mpr
    refine ⟨(k,b.map Prod.snd), (mem_orders_signed h _ _).mpr ⟨hp,hs⟩, ?_⟩
    exact congrArg (Prod.mk k) (List.zip_of_prod ha rfl).symm

/-- Even after the arms are reattached, projecting each plan onto its
leg list gives exactly the enumeration before pairing. -/
theorem plans_legs (a : Axis) :
    ((plans a).map (fun p => p.2.map Prod.snd)) =
    (orders (a.map Prod.snd)).map Prod.snd := by
  rw [plans, List.map_map]
  apply List.map_congr_left
  intro u hu
  exact List.map_snd_zip (by simp [(ordered hu).length_eq])

/-- A certificate for the determinant enumeration on a valid diagram. -/
theorem plans_exact {a : Axis} (h : (a.map Prod.snd).Pairwise (· > ·)) :
    ((plans a).map (fun p => p.2.map Prod.snd)).Nodup ∧
    (∀ ys, ys ∈ (plans a).map (fun p => p.2.map Prod.snd) ↔ ys.Perm (a.map Prod.snd)) ∧
    (∀ p ∈ plans a, p.2.map Prod.fst = a.map Prod.fst ∧
      p.1 = inversions (p.2.map Prod.snd)) := by
  rw [plans_legs]
  refine ⟨orders_nodup (h.imp (S := (· ≠ ·)) (fun hh => Nat.ne_of_gt hh)), fun _ => mem_orders_iff, ?_⟩
  rintro ⟨k,b⟩ hp
  obtain ⟨ha,_,hs⟩ := (mem_plans_signed h k b).mp hp
  exact ⟨ha,hs⟩

example : (2,[0,3,1]) ∈ orders [3,1,0] := by decide
example : (3,[0,1,3]) ∈ orders [3,1,0] := by decide

end HookLean.Paired
