import HookLean.PackedBits

/-!
# Permuting references to binary input tapes

These routines only copy tape references. Their complete lists of
permutations, inversion signs, and traversal charges agree with the
natural-number formulation in `PlanWork`. No decoding is required for
the external phase. Only the low bit of each leg is used.
-/

namespace HookLean.Packed.Bits

abbrev Ordering := Nat × List Tape
abbrev Plan := Nat × Axis
abbrev Triple := Plan × Plan × Plan
abbrev Pair := Plan × Plan

def encodeOrder (L : Nat) (u : PlanWork.Ordering) : Ordering :=
  (u.1, u.2.map (encode L))

def encodePlan (L : Nat) (u : Nat × Paired.Axis) : Plan :=
  (u.1, encodeAxis L u.2)

def encodePairPlan (L : Nat) : Paired.PlanPair → Pair :=
  Prod.map (encodePlan L) (encodePlan L)

def encodeTriple (L : Nat) : Dense.PlanTriple → Triple :=
  Prod.map (encodePlan L) (encodePairPlan L)

def insert (x : Tape) (t : Nat) : List Tape → List Ordering × Nat
  | [] => ([(t,[x])], 1)
  | y::ys =>
    let u := insert x (t+1) ys
    ((t,x::y::ys) :: u.1.map (fun v => (v.1,y::v.2)), u.2 + 1 + u.1.length)

theorem insert_eq (L x t : Nat) (xs : List Nat) :
    insert (encode L x) t (xs.map (encode L)) =
      Prod.map (List.map (encodeOrder L)) id (PlanWork.insert x t xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons y ys ih =>
    simp only [insert, PlanWork.insert, ih, List.map_cons, Prod.map, List.map_map, id_eq,
      List.length_map]
    rfl

def arrange : List Tape → List Ordering × Nat
  | [] => ([(0,[])], 1)
  | x::xs =>
    let prev := arrange xs
    let next := Dense.meterMap (fun u => insert x u.1 u.2) prev.1
    let flat := next.1.flatten
    (flat, prev.2 + next.2 + flat.length)

theorem arrange_eq (L : Nat) (xs : List Nat) :
    arrange (xs.map (encode L)) =
      Prod.map (List.map (encodeOrder L)) id (PlanWork.arrange xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : Dense.meterMap (fun u : Ordering => insert (encode L x) u.1 u.2)
        ((PlanWork.arrange xs).1.map (encodeOrder L)) =
        Prod.map (List.map (List.map (encodeOrder L))) id
          (Dense.meterMap (fun u => PlanWork.insert x u.1 u.2) (PlanWork.arrange xs).1) := by
      simp only [Dense.meterMap, List.map_map, Function.comp_def, encodeOrder, insert_eq,
        Prod.map, id_eq]
    simp only [List.map_cons, arrange, PlanWork.arrange, ih, Prod.map, id_eq, h,
      ← List.map_flatten, List.length_map]

def enumerate (a : Axis) : List Plan × Nat :=
  let u := arrange (a.map Prod.snd)
  (u.1.map (fun v => (v.1, (a.map Prod.fst).zip v.2)),
    a.length + u.2 + u.1.length * (2*a.length+1))

theorem enumerate_eq (L : Nat) (a : Paired.Axis) :
    enumerate (encodeAxis L a) =
      Prod.map (List.map (encodePlan L)) id (PlanWork.enumerate a) := by
  have h₁ : (encodeAxis L a).map Prod.fst = (a.map Prod.fst).map (encode L) := by
    simp only [encodeAxis, List.map_map, Function.comp_def, encodePair]
  have h₂ : (encodeAxis L a).map Prod.snd = (a.map Prod.snd).map (encode L) := by
    simp only [encodeAxis, List.map_map, Function.comp_def, encodePair]
  simp only [enumerate, h₁, h₂, encodeAxis_length, arrange_eq, PlanWork.enumerate,
    List.length_map, Prod.map, id_eq]
  simp only [List.map_map, Function.comp_def, encodeOrder, encodePlan,
    encodeAxis, List.zip_map_left, List.zip_map_right]
  rfl

theorem cross_eq {α β γ δ : Type} (f : α → γ) (g : β → δ) (xs : List α) (ys : List β) :
    PlanWork.cross (xs.map f) (ys.map g) =
      Prod.map (List.map (Prod.map f g)) id (PlanWork.cross xs ys) := by
  have he : Paired.pairs (xs.map f) (ys.map g) =
      (Paired.pairs xs ys).map (Prod.map f g) := by
    simp only [Paired.pairs, List.flatMap_map, List.map_flatMap, List.map_map]
    rfl
  simp only [PlanWork.cross, he, List.length_map, Prod.map, id_eq]

def triples (a b c : Axis) : List Triple × Nat :=
  let x := enumerate a
  let y := enumerate b
  let z := enumerate c
  let yz := PlanWork.cross y.1 z.1
  let xyz := PlanWork.cross x.1 yz.1
  (xyz.1, x.2 + y.2 + z.2 + yz.2 + xyz.2)

theorem triples_eq (L : Nat) (a b c : Paired.Axis) :
    triples (encodeAxis L a) (encodeAxis L b) (encodeAxis L c) =
      Prod.map (List.map (encodeTriple L)) id (PlanWork.triples a b c) := by
  simp only [triples, enumerate_eq, Prod.map, id_eq, cross_eq, PlanWork.triples]
  rfl

def doubles (a b : Axis) : List Pair × Nat :=
  let x := enumerate a
  let y := enumerate b
  let xy := PlanWork.cross x.1 y.1
  (xy.1, x.2 + y.2 + xy.2)

theorem doubles_eq (L : Nat) (a b : Paired.Axis) :
    doubles (encodeAxis L a) (encodeAxis L b) =
      Prod.map (List.map (encodePairPlan L)) id (PlanWork.doubles a b) := by
  simp only [doubles, enumerate_eq, Prod.map, id_eq, cross_eq, PlanWork.doubles]
  rfl

/-- The parity of the sum of the legs. -/
def phase (a : Axis) : Nat := (a.map fun x => (x.2.headD false).toNat).sum

theorem phase_eq {L : Nat} (h : 0 < L) (a : Paired.Axis) :
    phase (encodeAxis L a) % 2 = (a.map Prod.snd).sum % 2 := by
  cases L with
  | zero => omega
  | succ L =>
    induction a with
    | nil => rfl
    | cons x xs ih =>
      change ((x.2.testBit 0).toNat + phase (encodeAxis (L+1) xs)) % 2 =
        (x.2 + (xs.map Prod.snd).sum) % 2
      rw [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one, Nat.add_mod, ih,
        Nat.mod_mod, ← Nat.add_mod]

theorem phase_sign {L : Nat} (h : 0 < L) (a b c : Paired.Axis) (v : Int) :
    Dense.withSign (phase (encodeAxis L a ++ encodeAxis L b ++ encodeAxis L c)) v =
      Dense.withSign ((a++b++c).map Prod.snd).sum v := by
  rw [encodeAxis_append, encodeAxis_append, Dense.withSign, phase_eq h]
  rfl

end HookLean.Packed.Bits
