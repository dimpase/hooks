import HookLean

open HookLean

-- Pairs of cycle multiplicities and character values for the shape (2,1).
#eval let X := row 3 (jtSample [2,1])
      (Grid.layer 3 3).map fun a => (a, X a)

-- The standard representation occurs once in its own tensor square.
#eval fromSamples 3 (jtSample [2,1]) (jtSample [2,1]) (jtSample [2,1])
-- The same square contains each of the three hooks once.
#eval Paired.allHooks [(1,1)] [(1,1)] 3

-- Compare the two calculations for a non-hook first partition.
#eval fromSamples 4 (jtSample [2,2]) (jtSample [3,1]) (jtSample [3,1])
#eval Paired.signedFormula [(1,1),(0,0)] [(2,1)] [(2,1)] 4

-- Samples and subtractions in a complete sweep at n = 6.
#eval let w := Work.run (Grid.points 6) (jtSample [3,2,1]) 0 6
      (w.calls, w.subs)

