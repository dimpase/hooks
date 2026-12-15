import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Coverage and transitive axiom checks for both packages

Compare each library source tree against the modules actually loaded
by Lean. Check the axioms of every project declaration, including
private and generated declarations. A name's defining module decides
whether to check it, independently of its namespace.
-/

namespace HookLean.ProofAudit
open Lean Elab Command

private def sources (dir : System.FilePath) (root : Name) : IO (Array Name) := do
  let mut names := #[]
  for path in ← dir.walkDir do
    if path.extension == some "lean" then
      let rel := (path.withExtension "").components.drop dir.components.length
      names := names.push (rel.foldl Name.str root)
  return names

def check (roots : List (System.FilePath × Name)) : CommandElabM Unit := do
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut expected : NameSet := {}
  for (dir, root) in roots do
    let names ← sources dir root
    if names.isEmpty then throwError "No library sources in {dir}"
    for name in names.push root do
      unless modules.contains name do
        throwError "Library source {name} is missing from the imports"
      expected := expected.insert name
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  let mut withTheorems : NameSet := {}
  for (n, decl) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := modules[idx.toNat]!
    unless roots.any (fun p => p.2.isPrefixOf m) do continue
    unless expected.contains m do throwError "No corresponding library source for {m}"
    if decl.isAxiom then throwError "New axiom {n} in {m}"
    checked := checked + 1
    if decl.isTheorem then
      withTheorems := withTheorems.insert m
      theorems := theorems + 1
    for a in ← Lean.collectAxioms n do
      unless allowed.contains a do
        throwError "Unexpected axiom {a} in {n} from {m}"
  if theorems == 0 then throwError "No project theorems were imported"
  logInfo m!"Axiom audit passed for {checked} declarations in {expected.toArray.size} library modules. {theorems} theorems (including generated lemmas) in {withTheorems.toArray.size} modules."

end HookLean.ProofAudit
