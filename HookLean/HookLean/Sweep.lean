import HookLean.Extraction
import HookLean.Triangle
import HookLean.ClassBound

/-!
# Simultaneous interpolation

Start with one sample per grid point, recorded in a finite ordered map.
Each pass computes a new map using just the old one. In particular the
recursive difference expression in the specification is never evaluated
by the executable code. Points are padded by zeros through dimension n.
-/

namespace HookLean

abbrev Table := Std.TreeMap Point Int

/-- Build a table on a given domain. -/
def tabulate (d : List Point) (F : Values) : Table :=
  d.foldr (fun a t => t.insert a (F a)) ∅

def read (T : Table) (x : Point) := T[x]?.getD 0

theorem read_tabulate (d : List Point) (F : Values) {x : Point} (hx : x ∈ d) :
    read (tabulate d F) x = F x := by
  induction d with
  | nil => simp at hx
  | cons a d ih =>
    change read ((tabulate d F).insert a (F a)) x = _
    by_cases e : a = x
    · subst a; simp [read]
    · have h : x ∈ d := (List.mem_cons.mp hx).resolve_left (Ne.symm e)
      simpa [read, Std.TreeMap.getElem?_insert, Std.compare_eq_iff_eq, e] using ih h

/-- Binomial transform along one coordinate by adjacent differences. -/
def axis (i : Nat) (F : Values) (x : Point) : Int :=
  match x[i]? with
  | none => F x
  | some k => fastDiff k (fun t => F (x.set i t)) 0

/-- Cache the samples once and the result of each subsequent axis pass. -/
def sweep (d : List Point) (F : Values) (i : Nat) : Nat → Table
  | 0 => tabulate d F
  | r+1 =>
    let previous := sweep d F (i+1) r
    tabulate d (axis i (read previous))

/-- On valid coordinates the entire calculation stays in the lower set.
The proof also accounts for sampling just the restriction of F to the grid. -/
theorem sweep_correct {n : Nat} {F G : Values}
    (agree : ∀ x ∈ Grid.points n, F x = G x) (pre a : Point)
    (ha : pre ++ a ∈ Grid.points n) :
    read (sweep (Grid.points n) F pre.length a.length) (pre ++ a) =
      mixed a (fun x => G (pre ++ x)) := by
  induction a generalizing pre with
  | nil =>
    rw [List.length_nil, sweep, read_tabulate _ _ ha, agree _ ha]
    rfl
  | cons k ks ih =>
    have hj : (pre ++ k :: ks)[pre.length]? = some k := by
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [List.length_cons, sweep, read_tabulate _ _ ha, axis, hj]
    simp only [fastDiff_eq, mixed]
    apply diff_congr
    intro t _ ht
    have good := Grid.set_mem_points ha hj (show t ≤ k by omega)
    rw [List.set_append_right _ _ (Nat.le_refl _)] at good ⊢
    simp only [Nat.sub_self, List.set_cons_zero] at good ⊢
    simpa using ih (pre ++ [t]) (by simpa using good)

/-- A certificate on grid samples only. It is enough to know their values
on this finite set, without any identity over all evaluation points. -/
def SamplesFor (n : Nat) (F X : Values) : Prop :=
  ∀ x ∈ Grid.points n, F x = scaled n X x

/-- The returned closure holds one table and extracts rows by key.
The division is exact at each cycle type by row_scaled. -/
def row (n : Nat) (F : Values) : Values :=
  let result := sweep (Grid.points n) F 0 n
  fun a => read result a / (fact n : Int)

theorem row_scaled {n : Nat} {F X : Values} (h : SamplesFor n F X)
    {a : Point} (ha : a ∈ Grid.layer n n) :
    read (sweep (Grid.points n) F 0 n) a = (fact n : Int) * X a := by
  have mem : a ∈ Grid.points n := (List.mem_filter.mp ha).1
  have len := (Grid.mem_layer.mp ha).1
  have e := sweep_correct h [] a (by simpa using mem)
  simpa only [List.nil_append, List.length_nil, len, extract_scaled X ha] using e

theorem row_correct {n : Nat} {F X : Values} (h : SamplesFor n F X)
    {a : Point} (ha : a ∈ Grid.layer n n) : row n F a = X a := by
  unfold row
  rw [row_scaled h ha]
  exact Int.mul_ediv_cancel_left _ (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (fact_pos n)))

/-- Class sum with actual conjugacy class weights n!/z_a. -/
def fromSamples (n : Nat) (F G H : Values) : Int :=
  ClassBound.coefficient n (Grid.layer n n) (ClassBound.classSize n)
    (row n F) (row n G) (row n H)

theorem fromSamples_correct {n : Nat} {F G H X Y Z : Values} {g : Int}
    (hF : SamplesFor n F X) (hG : SamplesFor n G Y) (hH : SamplesFor n H Z)
    (h : ClassBound.numerator (Grid.layer n n) (ClassBound.classSize n) X Y Z =
      (fact n : Int) * g) :
    fromSamples n F G H = g := by
  unfold fromSamples
  exact (ClassBound.coefficient_congr (fun _ ha => row_correct hF ha)
    (fun _ ha => row_correct hG ha) (fun _ ha => row_correct hH ha)).trans
    (ClassBound.coefficient_eq h)

end HookLean
