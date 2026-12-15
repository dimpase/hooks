import HookLean.PackedDigits

/-!
# Stored vector and shared hook scans on binary targets

The hook tree does not need to store the integer prefixes. At depth
`j` each prefix is strictly less than `2^j`, so the new bit is exactly
zero in the first child and one in the second. The implementation
keeps just the arrays in the same order as the prefix list. The proof
identifies both answers and charges with the stored algorithms.
-/

namespace HookLean.Packed.Bits

open Dense Carry

variable {m : Nat} (p : Prices) (D : Nat) (A : List (Column m))

/-- Perform all vector updates from the prepared target buffer. -/
def scanDigits (T : Buffer) : Nat → Array Int × Nat
  | 0 => meterBasis p D (zero : Vec m)
  | j+1 =>
    let prev := scanDigits T j
    let next := meterPick p D A (read T j) j prev.1
    (next.1, prev.2 + next.2)

theorem pick_read (b : Vec m) (L j : Nat) (hj : j < L) (U : Array Int) :
    meterPick p D A (read (pack b L) j) j U = meterStep p D A b j U := by
  rw [read_pack b L j hj]
  change meterPick p D A (digitVec b j) j U = _
  simp only [meterPick, meterStep, meterFinish, pick_digitVec]

theorem scanDigits_pack (b : Vec m) (L j : Nat) (hj : j ≤ L) :
    scanDigits p D A (pack b L) j = meterTable p D A b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [scanDigits, meterTable, ih (by omega), pick_read p D A b L j hj]

def scanValue (T : Buffer) (L : Nat) : Int × Nat :=
  let out := scanDigits p D A T L
  (zeroEntry out.1, out.2 + p.read)

theorem scanValue_pack (b : Vec m) (L : Nat) :
    scanValue p D A (pack b L) L = meterValue p D A b L := by
  rw [scanValue, scanDigits_pack _ _ _ _ _ _ (Nat.le_refl _)]
  rfl

/-- Each shared parent is scanned once. Its incoming table determines
the previously selected low bits. Only the next bit changes here. -/
def splitDigits (T : Buffer) (r : Fin m) (j : Nat) (U : Array Int) :
    (Array Int × Array Int) × Nat :=
  let temp := meterPrepare p D (active A j) U
  let lo := meterFinish p D (leg (read T j) r 0) 0 temp.1
  let hi := meterFinish p D (leg (read T j) r 1) 0 temp.1
  ((lo.1, hi.1), temp.2 + lo.2 + hi.2 + A.length*p.filter + p.node)

theorem child_digit (b : Vec m) (r : Fin m) (j x t : Nat) (hx : x < 2^j) (ht : t ≤ 1) :
    leg (digitVec b j) r t = digitVec (leg b r (t*2^j+x)) j := by
  have hq : (t*2^j+x)/2^j = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt hx, Nat.zero_add]
  funext i
  by_cases h : i = r
  · simp only [leg, h, ite_true, digitVec, Nat.toNat_testBit, hq, Nat.mod_eq_of_lt
      (show t < 2 by omega)]
  · simp only [leg, h, ite_false, digitVec]

theorem splitDigits_pack (b : Vec m) (r : Fin m) (L j : Nat) (hj : j < L)
    (x : StoredNode) (hx : x.1 < 2^j) :
    splitDigits p D A (pack b L) r j x.2 =
      Prod.map (Prod.map Prod.snd Prod.snd) id (meterSplit p D A b r j x) := by
  have h : read (m := m) (pack b L) j = digitVec b j := read_pack _ _ _ hj
  simp only [splitDigits, h, child_digit b r j x.1 0 hx (by decide),
    child_digit b r j x.1 1 hx (by decide), Nat.zero_mul, Nat.one_mul,
    meterSplit, meterFinish, pick_digitVec, Prod.map, id_eq]

theorem prefix_lt (b : Vec m) (r : Fin m) (j : Nat) (x : StoredNode)
    (hx : x ∈ (meterNodes p D A b r j).1) : x.1 < 2^j := by
  rw [meterNodes_result] at hx
  induction j generalizing x with
  | zero =>
    simp only [Dense.nodes, List.mem_singleton] at hx
    subst x
    exact Nat.zero_lt_one
  | succ j ih =>
    rw [Dense.nodes] at hx
    rcases List.mem_append.mp hx with h | h <;>
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h <;>
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv <;>
      have := ih u hu <;> rw [Nat.pow_succ] <;> dsimp only <;> omega

def scanNodes (T : Buffer) (r : Fin m) : Nat → List (Array Int) × Nat
  | 0 =>
    let initial := meterBasis p D (zero : Vec m)
    ([initial.1],initial.2)
  | j+1 =>
    let prev := scanNodes T r j
    let level := meterMap (splitDigits p D A T r j) prev.1
    (level.1.map Prod.fst ++ level.1.map Prod.snd, prev.2 + level.2)

theorem scanNodes_pack (b : Vec m) (r : Fin m) (L j : Nat) (hj : j ≤ L) :
    scanNodes p D A (pack b L) r j =
      Prod.map (List.map Prod.snd) id (meterNodes p D A b r j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : ((meterNodes p D A b r j).1.map Prod.snd).map
        (splitDigits p D A (pack b L) r j) =
        ((meterNodes p D A b r j).1.map (meterSplit p D A b r j)).map
          (Prod.map (Prod.map Prod.snd Prod.snd) id) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro x hx
      exact splitDigits_pack p D A b r L j hj x (prefix_lt p D A b r j x hx)
    rw [scanNodes, meterNodes, ih (by omega)]
    simp only [meterMap, Prod.map, id_eq, h, List.map_append, List.map_map, Function.comp_def]

/-- Read the ordered leaves and suppress any padded outputs. -/
def scanLegs (T : Buffer) (r : Fin m) (L n : Nat) : List Int × Nat :=
  let tree := scanNodes p D A T r L
  let out := meterMap (fun u => (zeroEntry u, p.read + p.emit)) (tree.1.take n)
  (out.1, tree.2 + out.2)

theorem scanLegs_pack (b : Vec m) (r : Fin m) (L n : Nat) :
    scanLegs p D A (pack b L) r L n = meterLegs p D A b r L n := by
  rw [scanLegs, scanNodes_pack _ _ _ _ _ _ _ (Nat.le_refl _)]
  simp only [meterLegs, Prod.map, id_eq, ← List.map_take, meterMap, List.map_map,
    Function.comp_def]

end HookLean.Packed.Bits
