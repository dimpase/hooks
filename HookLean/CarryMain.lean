import HookLean.SparseInput

open HookLean Sparse

private def usage : IO UInt32 := do
  IO.eprintln "Pass two partitions for all hooks, or three for one coefficient."
  IO.eprintln "Use positive decreasing or equal rows (3,2,1) or decreasing Frobenius arms/legs (2,0/2,0)."
  IO.eprintln "All partitions must have the same positive size."
  return 2

def main (args : List String) : IO UInt32 := do
  let some axes := args.mapM Sparse.parse | return ← usage
  match axes with
  | [a,b] =>
    unless Paired.size a == Paired.size b do return ← usage
    IO.println (Sparse.hooks a b)
  | [a,b,c] =>
    unless Paired.size a == Paired.size b && Paired.size a == Paired.size c do return ← usage
    IO.println (Sparse.single a b c)
  | _ => return ← usage
  return 0
