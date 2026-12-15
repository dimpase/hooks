import HookLean

open HookLean

def parts (a : Point) : List Nat :=
  (((weights a.length).zip a).flatMap fun p => List.replicate p.2 p.1).reverse

def main : IO Unit := do
  for n in [1:11] do
    let classes := Grid.layer n n
    for a in classes do
      let shape := parts a
      let X := row n (jtSample shape)
      for b in classes do IO.println s!"{shape}|{parts b}|{X b}"
