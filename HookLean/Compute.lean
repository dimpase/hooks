import HookLean

open HookLean

private def parseShape (s : String) : Option (List Nat) := do
  let xs ← (s.splitOn ",").mapM String.toNat?
  guard (!xs.isEmpty && xs.all (· > 0) && ((xs.zip xs.tail).all fun p => p.1 ≥ p.2))
  return xs

private def usage : IO UInt32 := do
  IO.eprintln "Supply three partitions of the same positive integer in descending order."
  IO.eprintln "Example  lake env lean --run Compute.lean 2,2 3,1 3,1"
  return 2

/-- A small example calculator using the Laplace expansion of Jacobi–Trudi.
See the proof map for the scope of the general verification. -/
def main (args : List String) : IO UInt32 := do
  let some [a, b, c] := args.mapM parseShape | return ← usage
  unless a.sum == b.sum && a.sum == c.sum do return ← usage
  IO.println (fromSamples a.sum (jtSample a) (jtSample b) (jtSample c))
  return 0
