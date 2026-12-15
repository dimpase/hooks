import HookMathlib
import Lean

open Lean Elab Command

/-- Check transitive axiom dependencies of the theorems from the project modules,
including private and automatically generated lemmas. -/
def projectModule (m : Name) : Bool :=
  (`HookLean).isPrefixOf m || (`HookMathlib).isPrefixOf m

set_option maxHeartbeats 0 in
run_cmd do
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (n, decl) in env.constants.toList do
    if !decl.isTheorem then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    if !projectModule m then continue
    modules := modules.insert m
    count := count + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {n} from {m}"
  if count < 80 then throwError "Too few project theorems were imported"
  logInfo m!"Axiom audit passed for {count} theorem declarations (including generated lemmas) across {modules.toArray.size} modules."

