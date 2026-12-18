module

import Lean
import Lean.Replay

/-!
Run after compiling the project. Load the Triplet modules as data, then ask
Lean's kernel to check them again with only external dependencies imported.
Pass `--solution` to include the Palomar proof module in the same replay.
Both modes reuse Lean's own kernel. The independent kernel checks are separate.
-/

open Lean

private def proofModule (n : Name) : Bool :=
  (`Triplet).isPrefixOf n || n == `Solution

private def results : List Name :=
  [`TSO.conjecture1, `TSO.conjecture2, `TSO.conjecture3, `TSO.conjecture3_fixed,
    `TSO.connected_fixed, `TSO.connected_fixed_strict, `TSO.connected_fixed_value]

private def solutionResults : List Name :=
  [`TripletSombor.unicyclic_examples, `TripletSombor.conjecture1,
    `TripletSombor.balanced_example, `TripletSombor.conjecture2,
    `TripletSombor.spider_example, `TripletSombor.conjecture3,
    `TripletSombor.conjecture3_fixed, `TripletSombor.connected_corollary]

public def main (args : List String) : IO Unit := do
  let solution ← match args with
    | [] => pure false
    | ["--solution"] => pure true
    | _ => throw <| IO.userError "Usage: lean --run Replay.lean [--solution]"
  initSearchPath (← findSysroot)
  let root := if solution then `Solution else `Triplet
  -- The private part subsumes the public interface and retains the actual proof terms.
  let full ← importModules #[{ module := root }] {} (level := .private)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut deps : NameSet := {}
  let mut count := 0
  for mod in full.header.modules, data in full.header.moduleData do
    if mod.module == `Challenge then throw <| IO.userError "Proof imports Challenge"
    if !proofModule mod.module then continue
    unless mod.hasData && mod.importAll && data.isModule do
      throw <| IO.userError s!"Missing full module data for {mod.module}"
    count := count + 1
    for imp in data.imports do
      if !proofModule imp.module then deps := deps.insert imp.module
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then
        throw <| IO.userError s!"Unsupported declaration {ci.name}"
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      decls := decls.insert ci.name ci
  let imports := deps.toList.toArray.map fun n => ({ module := n } : Import)
  let base ← importModules imports {} (level := .private)
  for mod in base.header.moduleNames do
    if proofModule mod then throw <| IO.userError s!"Unexpected project import {mod}"
  IO.println s!"Project modules: {count}. Distinct declarations: {decls.size}."
  IO.println "Replaying declarations in a fresh dependency environment..."
  let checked ← base.toKernelEnv.replay decls
  for (n, _) in decls do
    unless (checked.find? n).isSome do throw <| IO.userError s!"Missing after replay: {n}"
  for n in results ++ (if solution then solutionResults else []) do
    unless decls.contains n && (checked.find? n).isSome && !base.contains n do
      throw <| IO.userError s!"Failed to replay {n}"
    IO.println s!"  OK  {n}"
  IO.println "Kernel replay passed."
