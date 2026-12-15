import HookLean.Paired

/-!
# Labelling the columns of the paired system

Keep the original column order, including repeated columns. Labels distinguish
different choices even if some of the underlying columns are equal. The row
numbers come in consecutive pairs, one pair for each diagonal box.
-/

namespace HookLean.Young.Arrays
open Carry Paired

abbrev Cell (d e f : Nat) := (Fin d × Bool) × (Fin e × Bool) × (Fin f × Bool)
abbrev Label (d e f : Nat) := Cell d e f ⊕ Fin (d+e+f)

variable {d e f : Nat}

/-- The column of an array entry or of a slack. -/
def column : Label d e f → Column (2*(d+e+f))
  | .inl p => cell _ (p.1.1.val, d+p.2.1.1.val, d+e+p.2.2.1.val)
      (p.1.2, p.2.1.2, p.2.2.2)
  | .inr i => slack _ i.val

/-- The executable order on the labelled variables. -/
def labels (d e f : Nat) : List (Label d e f) :=
  ((pairs (pairs (List.finRange d) (pairs (List.finRange e) (List.finRange f)))
      patterns).map fun p =>
    Sum.inl ((p.1.1,p.2.1), (p.1.2.1,p.2.2.1), (p.1.2.2,p.2.2.2))) ++
  (List.finRange (d+e+f)).map Sum.inr

private theorem map_pairs {α β γ δ : Type} (xs : List α) (ys : List β)
    (g : α → γ) (h : β → δ) :
    pairs (xs.map g) (ys.map h) = (pairs xs ys).map fun p => (g p.1, h p.2) := by
  simp only [pairs, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]

theorem labels_map (d e f : Nat) : (labels d e f).map column = system d e f := by
  have hr (n : Nat) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [system, blocks, hr, hr, hr, hr, List.map_map, List.map_map, map_pairs, map_pairs,
    ← List.map_id patterns, map_pairs]
  simp only [labels, List.map_append, List.map_map, Function.comp_def, column, id_eq]

private theorem nodup_pairs {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairs xs ys).Nodup := by
  unfold pairs
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_, ih hx.2, ?_⟩
    · exact List.Pairwise.map _ (by intro a b h he; exact h (congrArg Prod.snd he)) hy
    · intro a ha b hb
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨z, hz, h⟩ := List.mem_flatMap.mp hb
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp h
      intro he
      exact hx.1 ((show x = z from congrArg Prod.fst he).symm ▸ hz)

theorem labels_nodup (d e f : Nat) : (labels d e f).Nodup := by
  have hp : patterns.Nodup := by decide
  unfold labels
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · apply List.Pairwise.map _ _ (nodup_pairs
      (nodup_pairs (List.nodup_finRange d) (nodup_pairs (List.nodup_finRange e)
        (List.nodup_finRange f))) hp)
    rintro ⟨⟨i,j,k⟩,s,t,u⟩ ⟨⟨i',j',k'⟩,s',t',u'⟩ h he
    simp only [Sum.inl.injEq, Prod.mk.injEq] at he
    exact h (by simp [he])
  · exact List.Pairwise.map _ (fun _ _ h he => h (Sum.inr.inj he)) (List.nodup_finRange _)
  · intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inl_ne_inr

private theorem pairs_mem {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β}
    (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ pairs xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem mem_labels (v : Label d e f) : v ∈ labels d e f := by
  rcases v with ⟨⟨i,s⟩,⟨j,t⟩,⟨k,u⟩⟩ | i
  · have hp : (s,t,u) ∈ patterns := by cases s <;> cases t <;> cases u <;> decide
    exact List.mem_append_left _ (List.mem_map.mpr
      ⟨((i,j,k),(s,t,u)), pairs_mem (pairs_mem (List.mem_finRange _)
        (pairs_mem (List.mem_finRange _) (List.mem_finRange _))) hp, rfl⟩)
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)

/-! ### The two rows for each pair of planes -/

def posA (e f : Nat) (i : Fin d) : Fin (d+e+f) := ⟨i.val, by omega⟩
def posB (d f : Nat) (i : Fin e) : Fin (d+e+f) := ⟨d+i.val, by omega⟩
def posC (d e : Nat) (i : Fin f) : Fin (d+e+f) := ⟨d+e+i.val, by omega⟩

theorem all_positions (P : Fin (d+e+f) → Prop) :
    (∀ i, P i) ↔ (∀ i, P (posA e f i)) ∧
      (∀ j, P (posB d f j)) ∧ (∀ k, P (posC d e k)) := by
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _, fun _ => h _⟩
  · rintro ⟨ha,hb,hc⟩ i
    by_cases hi : i.val < d
    · exact ha ⟨i.val, hi⟩
    by_cases hj : i.val < d + e
    · have he : posB d f (⟨i.val-d, by omega⟩ : Fin e) = i := by
        apply Fin.ext; simp only [posB]; omega
      exact he ▸ hb _
    have he : posC d e (⟨i.val-(d+e), by omega⟩ : Fin f) = i := by
      apply Fin.ext; simp only [posC]; omega
    exact he ▸ hc _

variable {l : Nat}

def totalRow (i : Fin l) : Fin (2*l) := ⟨2*i.val, by omega⟩
def capRow (i : Fin l) : Fin (2*l) := ⟨2*i.val+1, by omega⟩

theorem all_rows (P : Fin (2*l) → Prop) :
    (∀ r, P r) ↔ ∀ i, P (totalRow i) ∧ P (capRow i) := by
  constructor
  · exact fun h _ => ⟨h _,h _⟩
  · intro h r
    let i : Fin l := ⟨r.val / 2, by omega⟩
    by_cases hr : r.val % 2 = 0
    · have he : totalRow i = r := by apply Fin.ext; simp only [totalRow, i]; omega
      exact he ▸ (h i).1
    · have he : capRow i = r := by apply Fin.ext; simp only [capRow, i]; omega
      exact he ▸ (h i).2

def coords (a b c : Axis) (i : Fin (a.length+b.length+c.length)) :=
  (a ++ b ++ c).getD i.val (0,0)

theorem coordsA (a b c : Axis) (i : Fin a.length) :
    coords a b c (posA _ _ i) = a.get i := by
  simp only [coords, posA, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (show i.val < (a++b).length by rw [List.length_append]; omega),
    List.getElem?_append_left i.isLt, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

theorem coordsB (a b c : Axis) (i : Fin b.length) :
    coords a b c (posB _ _ i) = b.get i := by
  simp only [coords, posB, List.getD_eq_getElem?_getD, List.getElem?_append_left
    (show a.length+i.val < (a++b).length by rw [List.length_append]; omega),
    List.getElem?_append_right (show a.length ≤ a.length+i.val by omega),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

theorem coordsC (a b c : Axis) (i : Fin c.length) :
    coords a b c (posC _ _ i) = c.get i := by
  simp only [coords, posC, List.getD_eq_getElem?_getD, List.getElem?_append_right
    (show (a++b).length ≤ a.length+b.length+i.val by rw [List.length_append]; omega),
    List.length_append, Nat.add_sub_cancel_left, List.getElem?_eq_getElem i.isLt, Option.getD_some]
  rfl

theorem rhs_total (a b c : Axis) (i : Fin (a.length+b.length+c.length)) :
    rhs a b c (totalRow i) = (coords a b c i).1 + (coords a b c i).2 + 1 := by
  simp only [rhs, totalRow, coords, show 2*i.val / 2 = i.val by omega,
    show 2*i.val % 2 = 0 by omega, ↓reduceIte]

theorem rhs_cap (a b c : Axis) (i : Fin (a.length+b.length+c.length)) :
    rhs a b c (capRow i) = (coords a b c i).2 := by
  simp only [rhs, capRow, coords, show (2*i.val+1) / 2 = i.val by omega,
    show (2*i.val+1) % 2 ≠ 0 by omega, ↓reduceIte]

/-- Membership of a cell in one prescribed plane. -/
def touches (r : Fin (d+e+f)) (s : Bool) (p : Cell d e f) : Bool :=
  (p.1.1.val == r.val && p.1.2 == s) ||
  (d+p.2.1.1.val == r.val && p.2.1.2 == s) ||
  (d+e+p.2.2.1.val == r.val && p.2.2.2 == s)

theorem touchesA (i : Fin d) (s : Bool) (p : Cell d e f) :
    touches (posA e f i) s p = true ↔ p.1 = (i,s) := by
  simp only [touches, posA, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Prod.ext_iff, Fin.ext_iff]
  grind

theorem touchesB (j : Fin e) (s : Bool) (p : Cell d e f) :
    touches (posB d f j) s p = true ↔ p.2.1 = (j,s) := by
  simp only [touches, posB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Prod.ext_iff, Fin.ext_iff]
  grind

theorem touchesC (k : Fin f) (s : Bool) (p : Cell d e f) :
    touches (posC d e k) s p = true ↔ p.2.2 = (k,s) := by
  simp only [touches, posC, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Prod.ext_iff, Fin.ext_iff]
  grind

theorem cell_total (r : Fin (d+e+f)) (p : Cell d e f) :
    (column (.inl p)).coeff (totalRow r) =
      (touches r false p).toNat + (touches r true p).toNat := by
  have ht (j : Nat) (b : Bool) : hits (2*r.val) j b = (j == r.val) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    omega
  simp only [column, cell, totalRow, ht, touches]
  by_cases ha : p.1.1.val = r.val
  · have hb : d+p.2.1.1.val ≠ r.val := by omega
    have hc : d+e+p.2.2.1.val ≠ r.val := by omega
    cases hs : p.1.2 <;> simp [ha,hb,hc]
  by_cases hb : d+p.2.1.1.val = r.val
  · have hc : d+e+p.2.2.1.val ≠ r.val := by omega
    cases hs : p.2.1.2 <;> simp [ha,hb,hc]
  by_cases hc : d+e+p.2.2.1.val = r.val
  · cases hs : p.2.2.2 <;> simp [ha,hb,hc]
  · simp [beq_eq_false_iff_ne.mpr ha, beq_eq_false_iff_ne.mpr hb, beq_eq_false_iff_ne.mpr hc]

theorem cell_cap (r : Fin (d+e+f)) (p : Cell d e f) :
    (column (.inl p)).coeff (capRow r) = (touches r true p).toNat := by
  have ht (j : Nat) (b : Bool) : hits (2*r.val+1) j b = (j == r.val && b == true) := by
    apply Bool.eq_iff_iff.mpr
    simp only [hits, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    grind
  simp only [column, cell, capRow, ht, touches]

theorem slack_total (r i : Fin (d+e+f)) :
    (column (d := d) (e := e) (f := f) (.inr i)).coeff (totalRow r) = 0 := by
  have hi : 2*r.val ≠ 2*i.val+1 := by omega
  simp [column, slack, totalRow, hi]

theorem slack_cap (r i : Fin (d+e+f)) :
    (column (d := d) (e := e) (f := f) (.inr i)).coeff (capRow r) = (i == r).toNat := by
  have he : (2*r.val+1 == 2*i.val+1) = (i == r) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Fin.ext_iff]
    omega
  simp only [column, slack, capRow, he]

end HookLean.Young.Arrays
