import HookMathlib.DoubleCube

/-!
# The central weights dominate in each parity

Holding the other two coordinates fixed, symmetric chains give an
injection into any weight closer to zero with the same parity. At even
parity the center contains a singleton chain, so the inequality is strict
along every nonzero axis. Swapping axes proves the full comparison.
-/

namespace HookLean.Young.Double.Cube

variable {j l m n : ℕ} {p p' q q' s s' : ℤ}

def bundle (u : Cube) : Bundle 4 := ((((u.a,u.b),u.c),u.d),u.x.segment)

def put (u : Cube) (v : Bundle 4) : Cube :=
  ⟨v.1.1.1.1, v.1.1.1.2, v.1.1.2, v.1.2, ⟨u.x.degree,v.2⟩, u.y,u.z,u.loop⟩

theorem pack_weight (u : Cube) : (Bundle.pack 4 u.bundle).weight = u.P := by
  simp only [bundle, Bundle.pack, Segment.weight_join, P]

theorem put_bundle (u : Cube) (v : Bundle 4) : (u.put v).bundle = v := rfl

private theorem put_at {u : Cube} (h : At j l m n p q s u) (v : Bundle 4)
    (he : Bundle.sizes 4 v = Bundle.sizes 4 u.bundle) (hw : (Bundle.pack 4 v).weight = p') :
    At j l m n p' q s (u.put v) := by
  simp only [Bundle.sizes, bundle, List.cons.injEq, and_true] at he
  obtain ⟨hx, hd, hc, hb, ha⟩ := he
  refine ⟨⟨?_,⟨h.xvalid.1,hx.trans h.xvalid.2⟩,h.yvalid,h.zvalid,h.bit⟩,?_,?_,?_⟩
  · simp only [put, degree, ha,hb,hc,hd]
    exact h.total
  · rw [← pack_weight, put_bundle, hw]
  · simp only [put, Q, ha,hb,hc,hd]
    exact h.second
  · simp only [put, S, ha,hb,hc,hd]
    exact h.third

def moveP (u : Cube) (p' : ℤ) : Cube := u.put (Bundle.move 4 u.bundle p')

theorem move_spec {u : Cube} (h : At j l m n p q s u) (hp : Closer p p') :
    At j l m n p' q s (u.moveP p') ∧
    (Bundle.pack 4 (u.moveP p').bundle).size = (Bundle.pack 4 u.bundle).size ∧
    (u.moveP p').moveP p = u := by
  obtain ⟨hw,hs,hl,hu⟩ := Bundle.move_spec 4 u.bundle
    (show Closer (Bundle.pack 4 u.bundle).weight p' by rw [pack_weight, h.first]; exact hp)
  refine ⟨put_at h _ hl hw, hs, ?_⟩
  rw [pack_weight, h.first] at hu
  rw [moveP, moveP, put_bundle, hu]
  rfl

private def closerP (hp : Closer p p') : Space j l m n p q s ↪ Space j l m n p' q s where
  toFun u := ⟨u.val.moveP p', (move_spec u.property hp).1⟩
  inj' := by
    intro u v he
    have h := congrArg (fun x : Space j l m n p' q s => x.val.moveP p) he
    change (u.val.moveP p').moveP p = (v.val.moveP p').moveP p at h
    rw [(move_spec u.property hp).2.2, (move_spec v.property hp).2.2] at h
    exact Subtype.ext h

theorem leP (hp : Closer p p') :
    Nat.card (Space j l m n p q s) ≤ Nat.card (Space j l m n p' q s) :=
  Nat.card_le_card_of_injective (closerP hp) (closerP hp).injective

theorem leQ (hq : Closer q q') :
    Nat.card (Space j l m n p q s) ≤ Nat.card (Space j l m n p q' s) := by
  rw [Nat.card_congr equivPQ, Nat.card_congr (equivPQ (q := q'))]
  exact leP hq

theorem leS (hs : Closer s s') :
    Nat.card (Space j l m n p q s) ≤ Nat.card (Space j l m n p q s') := by
  rw [Nat.card_congr equivPS, Nat.card_congr (equivPS (s := s'))]
  exact leP hs

/-- The two occupied unrestricted entries cancel completely in the
first chain. For odd total degree the spare bit is the trivial loop. -/
private def central (j l m n : ℕ) : Space j l m n 0 0 0 :=
  let o : Segment := ⟨0,0⟩
  let e : Track := ⟨0,o⟩
  ⟨⟨⟨j/2,0⟩, ⟨0,j/2⟩, o, o, e, e, e, j%2⟩, by
    refine ⟨⟨?_,⟨Nat.zero_le _,rfl⟩,⟨Nat.zero_le _,rfl⟩,⟨Nat.zero_le _,rfl⟩,?_⟩,?_,?_,?_⟩
    all_goals simp only [degree, P, Q, S, Segment.size, Segment.weight, o, e]; omega⟩

private theorem central_size (j l m n : ℕ) :
    (Bundle.pack 4 (central j l m n).val.bundle).size = 0 := by
  simp [central, bundle, Bundle.pack, Segment.size, Segment.join, Segment.cancel]

theorem ltP (hp : p % 2 = 0) (hne : p ≠ 0) :
    Nat.card (Space j l m n p 0 0) < Nat.card (Space j l m n 0 0 0) := by
  let f : Space j l m n p 0 0 ↪ Space j l m n 0 0 0 := closerP (Closer.zero hp)
  by_contra! h
  obtain ⟨u,hu⟩ := (f.injective.bijective_of_nat_card_le h).surjective (central j l m n)
  have he := congrArg (fun x : Space j l m n 0 0 0 => (Bundle.pack 4 x.val.bundle).size) hu
  change (Bundle.pack 4 (u.val.moveP 0).bundle).size =
    (Bundle.pack 4 (central j l m n).val.bundle).size at he
  rw [(move_spec u.property (Closer.zero hp)).2.1, central_size] at he
  have hle := (Bundle.pack 4 u.val.bundle).abs_le_size
  rw [he, pack_weight, u.property.first] at hle
  omega

theorem ltQ (hq : q % 2 = 0) (hne : q ≠ 0) :
    Nat.card (Space j l m n 0 q 0) < Nat.card (Space j l m n 0 0 0) := by
  rw [Nat.card_congr equivPQ, Nat.card_congr (equivPQ (p := 0) (q := 0))]
  exact ltP hq hne

theorem ltS (hs : s % 2 = 0) (hne : s ≠ 0) :
    Nat.card (Space j l m n 0 0 s) < Nat.card (Space j l m n 0 0 0) := by
  rw [Nat.card_congr equivPS, Nat.card_congr (equivPS (p := 0) (s := 0))]
  exact ltP hs hne

/-- Every nonzero even triple is strictly smaller than the central triple. -/
theorem even_lt (hp : p % 2 = 0) (hq : q % 2 = 0) (hs : s % 2 = 0)
    (hne : p ≠ 0 ∨ q ≠ 0 ∨ s ≠ 0) :
    Nat.card (Space j l m n p q s) < Nat.card (Space j l m n 0 0 0) := by
  rcases hne with h | h | h
  · exact (leQ (Closer.zero hq)).trans_lt ((leS (Closer.zero hs)).trans_lt (ltP hp h))
  · exact (leP (Closer.zero hp)).trans_lt ((leS (Closer.zero hs)).trans_lt (ltQ hq h))
  · exact (leP (Closer.zero hp)).trans_lt ((leQ (Closer.zero hq)).trans_lt (ltS hs h))

/-- Every odd triple is bounded by `(1,1,1)`. -/
theorem odd_le (hp : p % 2 = 1) (hq : q % 2 = 1) (hs : s % 2 = 1) :
    Nat.card (Space j l m n p q s) ≤ Nat.card (Space j l m n 1 1 1) :=
  (leP (Closer.one hp)).trans ((leQ (Closer.one hq)).trans (leS (Closer.one hs)))

end HookLean.Young.Double.Cube
