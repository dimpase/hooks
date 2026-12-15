import HookLean.SystemRun

/-!
# Binary hook tree

Both children of a node share the array produced by the column scan.
Only the parity of the last target row differs. No large integer prefix
is needed to generate the next level.
-/

namespace HookLean.BitModel.Index
open Dense Carry PlanWork BinaryWord

variable {W s m I U D : Nat}

/-- Pointwise refinement extends to a traversal that sums charges. -/
theorem map_refines {α β γ δ : Type} (E : α → β) (G : γ → δ)
    (f : β → δ × Nat) (g : α → γ × Nat) (xs : List α)
    (h : ∀ x ∈ xs, Refines G (f (E x)) (g x)) :
    Refines (List.map G) (meterMap f (xs.map E)) (meterMap g xs) := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    specialize ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have hx := h x List.mem_cons_self
    simp only [Refines, meterMap, List.map_cons, List.sum_cons, hx.1, List.cons.injEq,
      true_and] at ih ⊢
    exact ⟨ih.1,Nat.add_le_add hx.2 ih.2⟩

def splitDigits (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer)
    (r : Fin m) (j : Nat) (X : TableBits) : (TableBits × TableBits) × Nat :=
  let temp := prepare W s D (enabled A j) X
  let lo := pickTable W s I D (leg (Packed.Bits.read T j) r 0) temp.1
  let hi := pickTable W s I D (leg (Packed.Bits.read T j) r 1) temp.1
  ((lo.1,hi.1),temp.2+lo.2+hi.2+A.length*transfer W s + control W I)

theorem splitDigits_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (r : Fin m) (j : Nat)
    (X : Array Int) :
    Refines (Prod.map (pack s) (pack s)) (splitDigits W s I D A T r j (pack s X))
      (Packed.Bits.splitDigits (uniform U) D (A.map BinaryColumn.decode) T r j X) := by
  have h := prepare_refines hd hu (enabled A j) X
  rw [enabled_eq] at h
  have he (t : Nat) (ht : t ≤ 1) (i : Fin m) : leg (Packed.Bits.read T j) r t i ≤ 1 := by
    unfold leg
    split
    · exact ht
    · exact read_le T j i
  let out := (meterPrepare (uniform U) D (active (A.map BinaryColumn.decode) j) X).1
  have hlo := pickTable_refines hd hu _ (he 0 (by decide)) out
  have hhi := pickTable_refines hd hu _ (he 1 (by decide)) out
  simp only [splitDigits, Packed.Bits.splitDigits, h.1, List.length_map]
  exact ⟨Prod.ext hlo.1 hhi.1,
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2 hlo.2) hhi.2)
      (Nat.mul_le_mul_left _ (transfer_le hu))) (control_le hu)⟩

def scanNodes (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer)
    (r : Fin m) : Nat → List TableBits × Nat
  | 0 =>
    let x := initial W s D (zero : Vec m)
    ([x.1],x.2)
  | j+1 =>
    let prev := scanNodes W s I D A T r j
    let level := meterMap (splitDigits W s I D A T r j) prev.1
    (level.1.map Prod.fst ++ level.1.map Prod.snd, prev.2 + level.2)

theorem scanNodes_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (r : Fin m) (L : Nat) :
    Refines (List.map (pack s)) (scanNodes W s I D A T r L)
      (Packed.Bits.scanNodes (uniform U) D (A.map BinaryColumn.decode) T r L) := by
  induction L with
  | zero =>
    have h := initial_refines hd.half hu (zero : Vec m) (fun _ => Nat.two_pow_pos W)
    exact ⟨congrArg (fun a => [a]) h.1,h.2⟩
  | succ j ih =>
    have h := map_refines (pack s) (Prod.map (pack s) (pack s)) _ _
      (Packed.Bits.scanNodes (uniform U) D (A.map BinaryColumn.decode) T r j).1
      (fun x _ => splitDigits_refines hd hu A T r j x)
    simp only [scanNodes, Packed.Bits.scanNodes, ih.1]
    refine ⟨?_,Nat.add_le_add ih.2 h.2⟩
    rw [h.1, List.map_append]
    simp only [List.map_map, Function.comp_def, Prod.map]

def scanLegs (W s I D : Nat) (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer)
    (r : Fin m) (L n : Nat) : List Word × Nat :=
  let tree := scanNodes W s I D A T r L
  let out := meterMap (fun x => (entry s x, transfer W s + transfer W s)) (tree.1.take n)
  (out.1, tree.2 + out.2)

theorem scanLegs_refines (hd : Space W (2*D) m) (hu : units W s m I ≤ U)
    (A : List (BinaryColumn m)) (T : Packed.Bits.Buffer) (r : Fin m) (L n : Nat) :
    Refines (List.map (encode s)) (scanLegs W s I D A T r L n)
      (Packed.Bits.scanLegs (uniform U) D (A.map BinaryColumn.decode) T r L n) := by
  have h := scanNodes_refines hd hu A T r L
  have ht := transfer_le hu
  have hf := map_refines (pack s) (encode s) (fun x => (entry s x,transfer W s+transfer W s))
    (fun y => (zeroEntry y,U+U))
    ((Packed.Bits.scanNodes (uniform U) D (A.map BinaryColumn.decode) T r L).1.take n)
    (fun x _ => ⟨entry_pack s x,Nat.add_le_add ht ht⟩)
  simp only [scanLegs, Packed.Bits.scanLegs, h.1, ← List.map_take]
  exact ⟨hf.1,Nat.add_le_add h.2 hf.2⟩

end HookLean.BitModel.Index
