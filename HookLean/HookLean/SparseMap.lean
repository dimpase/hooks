import Std.Data.HashMap.Lemmas

/-!
# Signed sparse tables

Transport selected entries of a table into a second table, summing
the contributions and deleting exact zeros. The two lemmas below give
pointwise semantics when a destination has either one possible source
or none. The source and destination may use different types of keys.
-/

namespace HookLean.Sparse
open Std

section Table

variable {α : Type} [BEq α] [LawfulBEq α] [Hashable α]

abbrev Counts (α : Type) [BEq α] [Hashable α] := HashMap α Int

def put (D : Counts α) (k : α) (v : Int) : Counts α :=
  let n := D.getD k 0 + v
  if n == 0 then D.erase k else D.insert k n

theorem get_put (D : Counts α) (k w : α) (v : Int) :
    (put D k v).getD w 0 = D.getD w 0 + if k == w then v else 0 := by
  dsimp only [put]
  split <;> simp only [HashMap.getD_erase, HashMap.getD_insert, beq_iff_eq] at * <;>
    by_cases h : k = w <;> simp_all

end Table

variable {α β : Type} [BEq β] [LawfulBEq β] [Hashable β]

@[inline] def send (f : α → Option β) (s : Int) (D : Counts β) (x : α) (v : Int) :=
  match f x with
  | some k => put D k (s*v)
  | none => D

@[inline] def transport [BEq α] [Hashable α]
    (f : α → Option β) (s : Int) (T : Counts α) (D : Counts β) : Counts β :=
  T.fold (send f s) D

private theorem send_miss (f : α → Option β) (s : Int) (D : Counts β) (x : α) (w : β)
    (v : Int) (h : f x ≠ some w) :
    (send f s D x v).getD w 0 = D.getD w 0 := by
  unfold send
  cases he : f x with
  | none => rfl
  | some k =>
    have hn : k ≠ w := fun hk => h (hk ▸ he)
    simp [get_put, hn]

private theorem miss (f : α → Option β) (s : Int) (xs : List (α × Int)) (D : Counts β)
    (w : β) (h : ∀ p ∈ xs, f p.1 ≠ some w) :
    (xs.foldl (fun d p => send f s d p.1 p.2) D).getD w 0 = D.getD w 0 := by
  induction xs generalizing D with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun p hp => h p (List.mem_cons_of_mem _ hp)),
      send_miss f s D _ _ _ (h _ List.mem_cons_self)]

theorem transport_miss [BEq α] [Hashable α]
    (f : α → Option β) (s : Int) (T : Counts α) (D : Counts β) (w : β)
    (h : ∀ x, f x ≠ some w) :
    (transport f s T D).getD w 0 = D.getD w 0 := by
  rw [transport, HashMap.fold_eq_foldl_toList, miss _ _ _ _ _ (fun _ _ => h _)]

private theorem hit [BEq α] [LawfulBEq α]
    (f : α → Option β) (s : Int) (xs : List (α × Int)) (D : Counts β)
    (w : β) (k : α) (v : Int) (h : ∀ x, f x = some w ↔ x = k)
    (hn : xs.Pairwise (fun a b => (a.1 == b.1) = false)) (hk : (k,v) ∈ xs) :
    (xs.foldl (fun d p => send f s d p.1 p.2) D).getD w 0 = D.getD w 0 + s*v := by
  induction xs generalizing D with
  | nil => contradiction
  | cons p xs ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hk with he | hm
    · subst p
      have hg (a : α × Int) (ha : a ∈ xs) : f a.1 ≠ some w := by
        intro he
        have hx := hd a ha
        simp [(h _).mp he] at hx
      rw [miss _ _ _ _ _ hg]
      simp [send, (h k).mpr rfl, get_put]
    · have hg : f p.1 ≠ some w := by
        intro he
        have hx := hd _ hm
        simp [(h _).mp he] at hx
      rw [ih _ ht hm, send_miss _ _ _ _ _ _ hg]

theorem transport_hit [BEq α] [Hashable α] [LawfulBEq α]
    (f : α → Option β) (s : Int) (T : Counts α) (D : Counts β) (w : β) (k : α)
    (h : ∀ x, f x = some w ↔ x = k) :
    (transport f s T D).getD w 0 = D.getD w 0 + s*T.getD k 0 := by
  rw [transport, HashMap.fold_eq_foldl_toList, HashMap.getD_eq_getD_getElem? (m := T)]
  cases hv : T[k]? with
  | some v =>
    exact hit f s T.toList D w k v h HashMap.distinct_keys_toList
      (HashMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  | none =>
    have hg (p : α × Int) (hp : p ∈ T.toList) : f p.1 ≠ some w := by
      intro he
      have he' : T[p.1]? = some p.2 := HashMap.mem_toList_iff_getElem?_eq_some.mp hp
      rw [(h _).mp he, hv] at he'
      contradiction
    rw [miss _ _ _ _ _ hg]
    simp

end HookLean.Sparse
