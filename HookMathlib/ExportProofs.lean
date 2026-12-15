import LeanExport.Basic
import Lean.Compiler.Old

/-!
Export both project libraries and their complete dependency closure.
Filtering by source module includes private names and declarations in
namespaces other than HookLean. Only the compiler's partial copies of
recursive functions are omitted as roots. The total definitions stay in
the export. No filter is applied when following dependencies.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := `HookMathlib}] {}
  let mut names := #[]
  let mut copies := 0
  for (name, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    if m.getRoot == `HookLean || m.getRoot == `HookMathlib then
      if decl.isPartial && (Compiler.isUnsafeRecName? name).isSome then
        copies := copies + 1
        continue
      names := names.push name
  if names.isEmpty then throw (IO.userError "No project declarations to export")
  IO.eprintln s!"Skipping {copies} partial compiler copies as roots."
  IO.eprintln s!"Exporting {names.size} project declarations and their dependencies."
  LeanExport.dumpEnv env (some (names.qsort Name.lt).toList)
