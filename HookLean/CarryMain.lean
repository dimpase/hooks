import HookLean.Calculator

private def usage : IO UInt32 := do
  IO.eprintln "Pass two partitions for all hooks, or three for one coefficient."
  IO.eprintln "For a balanced product, put --tree before the three partitions."
  IO.eprintln "Use positive rows in nonincreasing order (3,2,1) or decreasing Frobenius arms/legs (2,0/2,0)."
  IO.eprintln "All partitions must have the same positive size."
  return 2

def main (args : List String) : IO UInt32 := do
  let some line := HookLean.Sparse.Calculator.command args | return ← usage
  IO.println line
  return 0
