import HookLean.SparseInput

/-!
# Round trips for the two decimal input formats

The comma separates ordinary decimal numerals. The slash separates
the two nonempty lists in Frobenius notation.
-/

namespace HookLean.Sparse
open Paired

def numbers (xs : List Nat) : String :=
  String.intercalate (String.singleton ',') (xs.map Nat.repr)

def coordinates (a : Axis) : String :=
  String.intercalate (String.singleton '/') [numbers (a.map Prod.fst), numbers (a.map Prod.snd)]

private theorem fields_intercalate (c : Char) (xs : List String) (hx : xs ≠ [])
    (h : ∀ s ∈ xs, c ∉ s.toList) :
    fields (String.intercalate (String.singleton c) xs) c = xs := by
  rw [fields, String.toList_split_intercalate h, ite_eq_right hx]

private theorem separator (n : Nat) (c : Char) (hc : c.isDigit = false) (hu : c ≠ '_') :
    c ∉ n.repr.toList := by
  intro h
  have he := (String.isNat_iff.mp (Nat.isNat_repr n)).2.1 c h
  simp [hc,hu] at he

theorem readNumbers_numbers (xs : List Nat) (hx : xs ≠ []) : readNumbers (numbers xs) = some xs := by
  have hh : xs.map Nat.repr ≠ [] := by simpa
  have hc : ∀ s ∈ xs.map Nat.repr, ',' ∉ s.toList := by
    intro s hs
    obtain ⟨n,_,rfl⟩ := List.mem_map.mp hs
    exact separator n _ (by decide) (by decide)
  rw [readNumbers, numbers, fields_intercalate _ _ hh hc]
  clear hx hh hc
  induction xs with
  | nil => rfl
  | cons n ns ih => simp [List.mapM_cons, ih]

theorem no_slash (xs : List Nat) : '/' ∉ (numbers xs).toList := by
  unfold numbers
  induction xs with
  | nil => simp
  | cons n ns ih =>
    have hn := separator n '/' (by decide) (by decide)
    cases ns with
    | nil => simpa using hn
    | cons m ms =>
      simp only [List.map_cons] at ih ⊢
      rw [String.intercalate_cons_cons, String.toList_append, String.toList_append]
      simp only [String.toList_singleton, List.mem_append, hn, ih]
      decide

theorem parse_numbers (xs : List Nat) (h : validRows xs) :
    parse (numbers xs) = some (fromRows xs) := by
  have he : xs ≠ [] := by rintro rfl; contradiction
  have hf : fields (numbers xs) '/' = [numbers xs] := by
    have := fields_intercalate '/' [numbers xs] (by simp) (by simp [no_slash])
    simpa using this
  simp [parse, hf, readNumbers_numbers _ he, h, guard]

theorem parse_coordinates (a : Axis) (h : valid a) : parse (coordinates a) = some a := by
  have he : a ≠ [] := by rintro rfl; contradiction
  have hp : a.map Prod.fst ≠ [] := by simpa
  have hq : a.map Prod.snd ≠ [] := by simpa
  have hf : fields (coordinates a) '/' = [numbers (a.map Prod.fst), numbers (a.map Prod.snd)] :=
    fields_intercalate _ _ (by simp) (by simp [no_slash])
  have hz : (a.map Prod.fst).zip (a.map Prod.snd) = a := (List.zip_of_prod rfl rfl).symm
  simp [parse, hf, readNumbers_numbers _ hp, readNumbers_numbers _ hq, hz, h, guard]

end HookLean.Sparse
