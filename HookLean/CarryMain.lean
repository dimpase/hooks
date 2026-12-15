import HookLean.SparseInput
import HookLean.SparseTree

open HookLean Sparse

private def usage : IO UInt32 := do
  IO.eprintln "Pass two partitions for all hooks, or three for one coefficient."
  IO.eprintln "For a balanced product, put --tree before the three partitions."
  IO.eprintln "Use positive rows in nonincreasing order (3,2,1) or decreasing Frobenius arms/legs (2,0/2,0)."
  IO.eprintln "All partitions must have the same positive size."
  return 2

def main (args : List String) : IO UInt32 := do
  let tree := args.head? == some "--tree"
  let args := if tree then args.tail else args
  let some axes := args.mapM Sparse.parse | return ← usage
  match axes with
  | [a,b] =>
    unless !tree && Paired.size a == Paired.size b do return ← usage
    IO.println (Sparse.hooks a b)
  | [a,b,c] =>
    unless Paired.size a == Paired.size b && Paired.size a == Paired.size c do return ← usage
    IO.println (if tree then Sparse.balanced a b c else Sparse.single a b c)
  | _ => return ← usage
  return 0
