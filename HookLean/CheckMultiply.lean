import HookLean.Karatsuba

/-!
Run with `lake env lean --run CheckMultiply.lean`. The integer
multiplications in this file are independent numerical checks.
-/

open HookLean BinaryWord

private def checkProduct (s : Nat) (x y : Int) : IO Unit := do
  let a := encode s x
  let b := encode s y
  let full := Karatsuba.full s a b
  let low := karatsuba s a b
  unless full.1.length == 2*s &&
      Input.decode full.1 == Input.decode a * Input.decode b &&
      full.2 ≤ 4096*3^(TreeWork.bits s) &&
      low.1 == encode s (x*y) && low.2 ≤ 4100*3^(TreeWork.bits s) do
    throw (IO.userError s!"Incorrect product at width {s} for inputs {x}, {y}")

def main : IO Unit := do
  let mut count := 0
  for s in [1:6] do
    let half : Nat := 2^(s-1)
    for x in [:2^s] do
      for y in [:2^s] do
        checkProduct s ((x:Int)-half) ((y:Int)-half)
        count := count + 1
  for s in [7,8,9,15,16,17,31,32,33,63,64,65,127,128,129] do
    let high := (2:Int)^(s-1)
    for (x,y) in [(-1,-1),(-high,high-1),(high-1,high-1),(high,0),
        (high+3,-high-1),(-2*high-7,2*high+9)] do
      checkProduct s x y
      count := count + 1
  IO.println s!"Checked {count} products on signed and unsigned binary words."
