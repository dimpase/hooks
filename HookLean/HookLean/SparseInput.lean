import HookLean.SparseHooks

/-!
# Input conventions for the sparse calculator

The algorithm consumes pairs of arm and leg lengths excluding each
corner. It accepts ordinary row lists as a convenience. Decimal text
is only an interface for these natural numbers.
-/

namespace HookLean.Sparse
open Paired

def valid (a : Axis) : Bool :=
  !a.isEmpty && decide ((a.map Prod.fst).Pairwise (· > ·)) &&
    decide ((a.map Prod.snd).Pairwise (· > ·))

def validRows (a : List Nat) : Bool :=
  !a.isEmpty && a.all (· > 0) && ((a.zip a.tail).all fun p => p.1 ≥ p.2)

/-- At a diagonal box, subtract the diagonal index plus one from
both the row length and the number of rows reaching its column. -/
def fromRows (a : List Nat) : Axis :=
  ((List.range a.length).filter (fun i => i < a.getD i 0)).map fun i =>
    (a.getD i 0 - (i+1), (a.filter (fun w => i < w)).length - (i+1))

def fields (s : String) (sep : Char) : List String :=
  (s.split sep).toList.map String.Slice.copy

def readNumbers (s : String) := (fields s ',').mapM String.toNat?

/-- Use `3,2,1` for the rows, or `2,0/2,0` for the same shape
in Frobenius notation. -/
def parse (s : String) : Option Axis := do
  match fields s '/' with
  | [rows] =>
    let a ← readNumbers rows
    guard (validRows a)
    return fromRows a
  | [arms, legs] =>
    let p ← readNumbers arms
    let q ← readNumbers legs
    guard (p.length == q.length)
    let a := p.zip q
    guard (valid a)
    return a
  | _ => none

end HookLean.Sparse
