import Lean
import Lean.Replay

/-!
Run after compiling the project. Load the declarations of the Triplet modules
as data, then ask Lean's kernel to check them again in an environment that
imports only the external dependencies. This is a second pass with the same
Lean kernel, not an independent implementation of that kernel.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{ module := `Triplet }] {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut count := 0
  for mod in full.header.moduleNames, data in full.header.moduleData do
    if !(`Triplet).isPrefixOf mod then continue
    count := count + 1
    for imp in data.imports do
      if !(`Triplet).isPrefixOf imp.module then deps := deps.insert imp.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      decls := decls.insert ci.name ci
  let imports := deps.toList.toArray.map fun n => ({ module := n } : Import)
  let base ← importModules imports {}
  for mod in base.header.moduleNames do
    if (`Triplet).isPrefixOf mod then throw <| IO.userError "Unexpected project import"
  IO.println s!"Project modules: {count}. Distinct declarations: {decls.size}."
  IO.println "Replaying declarations in a fresh dependency environment..."
  let checked ← base.replay decls
  for (n, _) in decls do
    unless checked.contains n do throw <| IO.userError s!"Missing after replay: {n}"
  for n in [`TSO.conjecture1, `TSO.conjecture2, `TSO.conjecture3, `TSO.conjecture3_fixed,
      `TSO.connected_fixed, `TSO.connected_fixed_strict, `TSO.connected_fixed_value] do
    unless decls.contains n && checked.contains n && !base.contains n do
      throw <| IO.userError s!"Failed to replay {n}"
    IO.println s!"  OK  {n}"
  IO.println "Kernel replay passed."
