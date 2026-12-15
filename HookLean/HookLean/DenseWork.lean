import HookLean.DenseTree

/-!
# Stored-table charges across all determinant terms

The prices count table operations, phase and sign applications, additions
in the outer sums and integer list entries. Construction of the plans,
the column descriptions and the right hand sides is outside this model.
The rank factor includes all permutation choices and the size of one
temporary table.
-/

namespace HookLean.Dense
open Paired

variable (p : Prices)

/-- One common factor for all the temporary states and permutations. -/
def rankFactor (k : Nat) := 2 ^ (24*k + (k.log2+1)*(15*k))

/-- Price bound for one parent per possible temporary state. -/
def Prices.perParent (k : Nat) : Nat := p.parent (8*k^3+3*k)

private theorem absorb {W C c d : Nat} (hW : 0 < W) (h : c ≤ W*C) :
    c+d ≤ W*(C+d) := by
  rw [Nat.mul_add]
  exact Nat.add_le_add h (Nat.le_mul_of_pos_left d hW)

/-! ### One triple of partitions -/

/-- Phase, the two signs, one intermediate output and the addition to
the outer signed sum. -/
def Prices.termExtra : Nat := p.phase + p.sign + p.sign + p.emit + p.add

def Prices.single (k n : Nat) : Nat :=
  p.slot + (n.log2+1)*p.perParent k + p.read + p.termExtra

def meterSignedTerm (k n : Nat) (t : PlanTriple) : Int × Nat :=
  let a := t.1.2
  let b := t.2.1.2
  let c := t.2.2.2
  let v := meterValue p (8*k^2) (system a.length b.length c.length) (rhs a b c) (n.log2+1)
  let z := withSign ((a ++ b ++ c).map Prod.snd).sum v.1
  (withSign (t.1.1 + t.2.1.1 + t.2.2.1) z, v.2 + p.termExtra)

def meterSignedFormula (k : Nat) (a b c : Axis) (n : Nat) : Int × Nat :=
  let terms := meterMap (meterSignedTerm p k n) (pairs (plans a) (pairs (plans b) (plans c)))
  (terms.1.sum, terms.2)

theorem meterSignedTerm_result (k n : Nat) (t : PlanTriple) :
    (meterSignedTerm p k n t).1 = signedTerm k n t := by
  simp only [meterSignedTerm, meterValue_result, signedTerm, contribution]

theorem meterSignedFormula_result (k : Nat) (a b c : Axis) (n : Nat) :
    (meterSignedFormula p k a b c n).1 = signedFormula k a b c n := by
  simp only [meterSignedFormula, meterMap_result, meterSignedTerm_result, signedFormula]

theorem meterSignedTerm_le (k : Nat) (hk : 0 < k) (n : Nat) (t : PlanTriple)
    (hd : t.1.2.length ≤ k) (he : t.2.1.2.length ≤ k) (hf : t.2.2.2.length ≤ k) :
    (meterSignedTerm p k n t).2 ≤
      (2*(8*k^2))^(2*(t.1.2.length+t.2.1.2.length+t.2.2.2.length)) * p.single k n := by
  unfold meterSignedTerm Prices.single
  dsimp only
  apply absorb (temporary_pos _ (StateBound.width_pos hk) _)
  refine Nat.le_trans (meterValue_le p _ (StateBound.width_pos hk) _ _ _) ?_
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (p.parent_mono (StateBound.column_count _ _ _ _ hd he hf))) _) _)

theorem meterSignedFormula_boxes (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (meterSignedFormula p k a b c n).2 ≤
      fact a.length * fact b.length * fact c.length *
        (2*(8*k^2))^(2*(a.length+b.length+c.length)) * p.single k n := by
  let ts := pairs (plans a) (pairs (plans b) (plans c))
  let M := (2*(8*k^2))^(2*(a.length+b.length+c.length))
  have h : ∀ t ∈ ts, (meterSignedTerm p k n t).2 ≤ M * p.single k n := by
    intro t ht
    obtain ⟨ha,hbc⟩ := mem_pairs ht
    obtain ⟨hb,hc⟩ := mem_pairs hbc
    have da := StateBound.plan_rank ha
    have db := StateBound.plan_rank hb
    have dc := StateBound.plan_rank hc
    have h := meterSignedTerm_le p k hk n t (da ▸ hd) (db ▸ he) (dc ▸ hf)
    simpa only [da, db, dc] using h
  refine Nat.le_trans (meterMap_le _ ts _ h) ?_
  rw [← Nat.mul_assoc, show ts.length = _ from triple_count a b c]
  exact Nat.le_refl _

theorem meterSignedFormula_le (k : Nat) (hk : 0 < k) (a b c : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (hf : c.length ≤ k) (n : Nat) :
    (meterSignedFormula p k a b c n).2 ≤ rankFactor k * p.single k n := by
  apply Nat.le_trans (meterSignedFormula_boxes p k hk a b c hd he hf n)
  exact Nat.mul_le_mul_right _ (StateBound.temporary_rank_factor _ _ _ _ hk hd he hf)

/-! ### All hooks for the last partition -/

def Prices.hookRow (k n : Nat) : Nat :=
  p.slot + (2^(n.log2+1)-1)*p.perParent k + n*(p.read+p.emit) + n*(p.phase+p.sign+p.emit)

def Prices.row (k n : Nat) : Nat := p.hookRow k n + n*(p.sign+p.add+p.emit)

def meterHooks (k : Nat) (a b : Axis) (n : Nat) : List Int × Nat :=
  let vals := meterLegs p (8*k^2) (system a.length b.length 1) (rhs a b (hook n 0))
    (lastRow a b) (n.log2+1) n
  let xs := List.zipWith (fun t v => withSign ((a ++ b ++ hook n t).map Prod.snd).sum v)
    (List.range n) vals.1
  (xs, vals.2 + xs.length * (p.phase + p.sign + p.emit))

def meterAddRow (k n : Nat) (t : PlanPair) (acc : List Int) : List Int × Nat :=
  let row := meterHooks p k t.1.2 t.2.2 n
  let xs := List.zipWith (fun x y => withSign (t.1.1 + t.2.1) x + y) row.1 acc
  (xs, row.2 + xs.length * (p.sign + p.add + p.emit))

def meterBatch (k n : Nat) : List PlanPair → List Int × Nat
  | [] => (List.replicate n 0, n*p.emit)
  | t :: ts =>
    let acc := meterBatch k n ts
    let out := meterAddRow p k n t acc.1
    (out.1, acc.2 + out.2)

def meterAllHooks (k : Nat) (a b : Axis) (n : Nat) : List Int × Nat :=
  meterBatch p k n (pairs (plans a) (plans b))

theorem meterHooks_result (k : Nat) (a b : Axis) (n : Nat) :
    (meterHooks p k a b n).1 = hooks k a b n := by
  simp only [meterHooks, meterLegs_result, hooks]

theorem meterAddRow_result (k n : Nat) (t : PlanPair) (acc : List Int) :
    (meterAddRow p k n t acc).1 = addRow k n t acc := by
  simp only [meterAddRow, meterHooks_result, addRow]

theorem meterBatch_result (k n : Nat) (ts : List PlanPair) :
    (meterBatch p k n ts).1 = batch k ts n := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [meterBatch, meterAddRow_result, ih]
    rfl

theorem meterAllHooks_result (k : Nat) (a b : Axis) (n : Nat) :
    (meterAllHooks p k a b n).1 = allHooks k a b n := meterBatch_result ..

theorem meterHooks_le (k : Nat) (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    (meterHooks p k a b n).2 ≤ (2*(8*k^2))^(2*(a.length+b.length+1)) * p.hookRow k n := by
  simp only [meterHooks, List.length_zipWith, List.length_range, meterLegs_result,
    allLegs_length, Nat.min_eq_left (log_capacity n), Nat.min_self, Prices.hookRow]
  apply absorb (temporary_pos _ (StateBound.width_pos hk) _)
  refine Nat.le_trans (meterLegs_le p _ (StateBound.width_pos hk) _ _ _ _ _) ?_
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (p.parent_mono (StateBound.column_count _ _ _ _ hd he hk))) _) _)

theorem meterAddRow_le (k : Nat) (hk : 0 < k) (n : Nat) (t : PlanPair)
    (hd : t.1.2.length ≤ k) (he : t.2.2.length ≤ k) (acc : List Int) :
    (meterAddRow p k n t acc).2 ≤
      (2*(8*k^2))^(2*(t.1.2.length+t.2.2.length+1)) * p.row k n := by
  simp only [meterAddRow, List.length_zipWith, meterHooks_result, hooks_length, Prices.row]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) _) ?_
  exact absorb (temporary_pos _ (StateBound.width_pos hk) _)
    (meterHooks_le p k hk _ _ hd he n)

theorem meterBatch_le (k n : Nat) (ts : List PlanPair) (B : Nat)
    (h : ∀ t ∈ ts, ∀ acc, (meterAddRow p k n t acc).2 ≤ B) :
    (meterBatch p k n ts).2 ≤ n*p.emit + ts.length * B := by
  induction ts with
  | nil => simp [meterBatch]
  | cons t ts ih =>
    rw [meterBatch, List.length_cons, Nat.succ_mul ts.length, ← Nat.add_assoc]
    exact Nat.add_le_add (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      (h t List.mem_cons_self _)

theorem meterAllHooks_boxes (k : Nat) (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    (meterAllHooks p k a b n).2 ≤ n*p.emit +
      fact a.length * fact b.length * (2*(8*k^2))^(2*(a.length+b.length+1)) * p.row k n := by
  let ts := pairs (plans a) (plans b)
  let M := (2*(8*k^2))^(2*(a.length+b.length+1))
  have h : ∀ t ∈ ts, ∀ acc, (meterAddRow p k n t acc).2 ≤ M * p.row k n := by
    intro t ht acc
    obtain ⟨ha,hb⟩ := mem_pairs ht
    have da := StateBound.plan_rank ha
    have db := StateBound.plan_rank hb
    have h := meterAddRow_le p k hk n t (da ▸ hd) (db ▸ he) acc
    simpa only [da, db] using h
  refine Nat.le_trans (meterBatch_le p k n ts _ h) (Nat.add_le_add_left ?_ _)
  rw [← Nat.mul_assoc, show ts.length = _ from pairs_length (plans a) (plans b),
    plans_length, plans_length]
  exact Nat.le_refl _

theorem meterAllHooks_le (k : Nat) (hk : 0 < k) (a b : Axis)
    (hd : a.length ≤ k) (he : b.length ≤ k) (n : Nat) :
    (meterAllHooks p k a b n).2 ≤ n*p.emit + rankFactor k * p.row k n := by
  apply Nat.le_trans (meterAllHooks_boxes p k hk a b hd he n)
  apply Nat.add_le_add_left
  have hr := StateBound.temporary_rank_factor a.length b.length 1 k hk hd he hk
  rw [show fact 1 = 1 by rfl, Nat.mul_one] at hr
  exact Nat.mul_le_mul_right _ hr

end HookLean.Dense
