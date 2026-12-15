import HookMathlib.ArraySystem

/-!
# Bijection between arrays with chosen margins and solutions

An array and its three choices of even margins are recorded together. The
margins are recovered from its entries, and the slacks in the paired system
are recovered by subtraction. The bound on the number of digits is the
only use of `n` in packing the values into words.
-/

noncomputable section
namespace HookLean.Young.Arrays
open Paired

variable {a b c : Axis} {n j : ℕ}

abbrev Box (a b c : Axis) (n : ℕ) :=
  Cell a.length b.length c.length → Fin (n+1)

abbrev Data (a b c : Axis) (n : ℕ) :=
  Choice a × Choice b × Choice c × Box a b c n

def entries (y : Data a b c n) (p : Cell a.length b.length c.length) : ℕ :=
  (y.2.2.2 p).val

def Allowed (a b c : Axis) {n : ℕ} (y : Data a b c n) : Prop :=
  Admissible Prod.snd Prod.snd Prod.snd
    (margin a y.1) (margin b y.2.1) (margin c y.2.2.1) y.2.2.2

abbrev Records (a b c : Axis) (n : ℕ) := {y : Data a b c n // Allowed a b c y}
abbrev Solutions (a b c : Axis) (j : ℕ) := {x : Values a b c j // Valid a b c x}
abbrev HitWords (a b c : Axis) (j : ℕ) :=
  {w : Binary.Words (@column a.length b.length c.length) j //
    Valid a b c (Binary.pack column j w)}

theorem allowed_iff (y : Data a b c n) :
    Allowed a b c y ↔
      (∀ i s, plane (entries y) (posA _ _ i) s = margin a y.1 (i,s)) ∧
      (∀ i s, plane (entries y) (posB _ _ i) s = margin b y.2.1 (i,s)) ∧
      (∀ i s, plane (entries y) (posC _ _ i) s = margin c y.2.2.1 (i,s)) ∧
      (∀ p, marked (p.1.2,p.2.1.2,p.2.2.2) = true → entries y p ≤ 1) := by
  simp only [Allowed, Admissible, Prod.forall, planeA, planeB, planeC, entries]

theorem allowed_balanced {y : Data a b c n} (hy : Allowed a b c y) :
    Balanced a b c (entries y) := by
  obtain ⟨hA,hB,hC,_⟩ := (allowed_iff y).mp hy
  exact (balanced_iff _).mpr
    ⟨fits_of_margin _ hA, fits_of_margin _ hB, fits_of_margin _ hC⟩

/-- The choices of even margins are forced in an admissible record. -/
theorem record_ext {y z : Records a b c n} (h : entries y.val = entries z.val) : y = z := by
  obtain ⟨ha,hb,hc,_⟩ := (allowed_iff _).mp y.property
  obtain ⟨ha',hb',hc',_⟩ := (allowed_iff _).mp z.property
  rw [h] at ha hb hc
  apply Subtype.ext
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact funext fun i => Fin.ext ((ha i true).symm.trans (ha' i true))
  · exact funext fun i => Fin.ext ((hb i true).symm.trans (hb' i true))
  · exact funext fun i => Fin.ext ((hc i true).symm.trans (hc' i true))
  · exact funext fun p => Fin.ext (congrFun h p)

/-- Complete the array by its unique nonnegative slacks. -/
def fill (a b c : Axis) (X : Cell a.length b.length c.length → ℕ) :
    Label a.length b.length c.length → ℕ
  | .inl p => X p
  | .inr r => (coords a b c r).2 - plane X r true

variable (ha : size a = n) (hb : size b = n) (hc : size c = n)
  (hbits : n < 2^(j+1))

include ha hb hc hbits in
theorem fill_lt (y : Records a b c n) (v : Label a.length b.length c.length) :
    fill a b c (entries y.val) v < 2 ^ Binary.width (j+1) (column v) := by
  cases v with
  | inl p =>
    by_cases hm : marked (p.1.2,p.2.1.2,p.2.2.2) = true
    · have hp := ((allowed_iff _).mp y.property).2.2.2 p hm
      simp [fill, Binary.width, column, cell, hm]
      omega
    · have hp : entries y.val p ≤ n := Nat.le_of_lt_succ (y.val.2.2.2 p).isLt
      simpa [fill, Binary.width, column, cell, hm] using hp.trans_lt hbits
  | inr r =>
    have hr := rhs_le a b c n ha hb hc (capRow r)
    rw [rhs_cap] at hr
    simp only [fill, column, slack, Binary.width, Bool.false_eq_true, ↓reduceIte]
    exact (Nat.sub_le _ _).trans_lt (hr.trans_lt hbits)

def encode (y : Records a b c n) : Solutions a b c (j+1) :=
  let x : Values a b c (j+1) :=
    fun v => ⟨fill a b c (entries y.val) v, fill_lt ha hb hc hbits y v⟩
  ⟨x, by
    apply (valid_iff x).mpr
    intro r
    have h := allowed_balanced y.property r
    exact ⟨h.1, Nat.add_sub_of_le h.2⟩⟩

def decode (x : Solutions a b c (j+1)) : Records a b c n :=
  let h := (balanced_iff _).mp (valid_balanced x.property)
  let y : Data a b c n := (recover h.1, recover h.2.1, recover h.2.2,
    fun p => ⟨entry x.val p, Nat.lt_succ_of_le (entry_le ha hb hc x.property p)⟩)
  ⟨y, (allowed_iff y).mpr ⟨recovered_margin h.1, recovered_margin h.2.1, recovered_margin h.2.2,
    marked_le x.val⟩⟩

/-- The equation solutions and the arrays with prescribed margins contain
exactly the same information. -/
def recordsEquiv : Records a b c n ≃ Solutions a b c (j+1) where
  toFun := encode ha hb hc hbits
  invFun := decode ha hb hc
  left_inv _ := record_ext rfl
  right_inv x := Subtype.ext (valid_ext (encode ha hb hc hbits (decode ha hb hc x)).property
    x.property rfl)

theorem encoded_entry (y : Records a b c n) :
    entry (recordsEquiv ha hb hc hbits y).val = entries y.val := rfl

/-- Reindex a solution by its separate active binary digits. -/
def wordsEquiv (a b c : Axis) (j : ℕ) : HitWords a b c j ≃ Solutions a b c j :=
  Equiv.subtypeEquivOfSubtype (Binary.pack column j)

/-- The requested correspondence all the way down to bit assignments. -/
def assignmentEquiv : Records a b c n ≃ HitWords a b c (j+1) :=
  (recordsEquiv ha hb hc hbits).trans (wordsEquiv a b c (j+1)).symm

end HookLean.Young.Arrays
