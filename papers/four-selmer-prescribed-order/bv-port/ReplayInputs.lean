import Lean.CoreM
import Lean.Replay

/-! Replay just the project DAG, starting from its non-project imports.
Like LeanChecker in Lean 4.36, we use the last available olean part
and the standard kernel replay API. This is a verification driver,
not an import of any theorem in the paper. Run from the scratch root. -/
open Lean
namespace ReplayInputs

structure Graph where
  seen : NameSet := {}
  base : NameSet := {}
  order : Array (Name × ModuleData) := #[]

def localModule (n : Name) : IO Bool := do
  if (`Mathlib).isPrefixOf n then return false
  let root := (← IO.currentDir) / "out"
  let p := root / (n.toString.replace "." "/" ++ ".olean")
  if !(← p.pathExists) then return false
  unless (← IO.FS.realPath p) == (← IO.FS.realPath (← findOLean n)) do
    throw <| IO.userError s!"shadowed module {n}"
  return true

partial def visit (n : Name) : StateT Graph IO Unit := do
  if (← get).seen.contains n then return
  modify fun g => {g with seen := g.seen.insert n}
  if !(← localModule n) then
    modify fun g => {g with base := g.base.insert n}
    return
  let m ← findOLean n
  let mut files := #[m]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let p := level.adjustFileName m
    if ← p.pathExists then files := files.push p
  let data ← readModuleDataParts files
  if h : 0 < data.size then
    for dep in data[0].1.imports do visit dep.module
    modify fun g => {g with order := g.order.push (n, data[data.size-1].1)}
  else
    throw <| IO.userError s!"no module data {n}"

def verify (targets : List Name) : IO Unit := do
  let (_,g) ← (targets.forM visit).run {}
  let imports : Array Import := g.base.toList.toArray.map fun m => {module := m}
  unless !targets.isEmpty && targets.all (fun t => g.order.any (·.1 == t)) do
    throw <| IO.userError "every target must be in out"
  IO.println s!"Targets {targets}, local modules {g.order.size}"
  let base ← importModules (loadExts := false) imports {} 0
  for m in base.header.moduleNames do
    if ← localModule m then
      throw <| IO.userError s!"base imports local module {m}"
  IO.println s!"Base modules {base.header.moduleNames.size}"
  let mut env := base.toKernelEnv
  for (name,mod) in g.order do
    let mut entries := {}
    for ci in mod.constants do
      entries := entries.insert ci.name ci
    env ← env.replay entries
    IO.println s!"replayed {name} {mod.constants.size}"
    (← IO.getStdout).flush
  IO.println s!"complete {g.order.size}"

end ReplayInputs

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  ReplayInputs.verify (args.map String.toName)
