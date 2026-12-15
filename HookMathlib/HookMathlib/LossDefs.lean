import HookMathlib.RestrictionDefs

/-!
# The first margins outside the stable range

For one gap of size `m` the second line is invalid when it loses
`m+1` boxes. The first line is invalid when it loses `m+1` and its
mate loses none. The alternative, an overlap of one column, will be
treated by shifting the first row.
-/

namespace HookLean.Young.Loss

def mate (p : Side 2) : Side 2 := (p.1, if p.2 = 0 then 1 else 0)

def Invalid (m : ℕ) (p : Side 2) (r : Side 2 → ℕ) : Prop :=
  r p = m+1 ∧ (p.2 = 0 → r (mate p) = 0)

abbrev Bad (m j : ℕ) (p : Side 2) :=
  {F : FullFlow 2 j 0 // Invalid m p (rowSum F.val)}

abbrev BadAny (m j : ℕ) :=
  {F : FullFlow 2 j 0 // ∃ p, Invalid m p (rowSum F.val)}

def Shifted (D D' : YoungDiagram) : Prop :=
  D'.rowLen 0 = D.rowLen 0 + 1 ∧ ∀ k, D'.rowLen (k+1) = D.rowLen (k+1)

end HookLean.Young.Loss
