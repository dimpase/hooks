import Lean.Elab.ParseImportsFast
import Lean.Util.Path

/-!
Find cache roots without building the project first. The Mathlib cache
follows imports *within* Mathlib. Follow the project and Tau Ceti headers
ourselves so that the cache also covers their indirect Mathlib imports.
-/

open Lean

def main : IO Unit := do
  let searchPath ← getSrcSearchPath
  let mut pending := [`HookMathlib]
  let mut visited : NameSet := {}
  while let m :: rest := pending do
    pending := rest
    if visited.contains m then continue
    visited := visited.insert m
    if m.getRoot == `Mathlib then
      IO.println m
    else if [`HookMathlib, `TauCeti, `scripts].contains m.getRoot then
      let path ← findLean searchPath m
      let header ← parseImports' (← IO.FS.readFile path) path.toString
      for i in header.imports do
        pending := i.module :: pending
