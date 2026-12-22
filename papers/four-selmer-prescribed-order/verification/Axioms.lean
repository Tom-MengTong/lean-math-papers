import Lean.CoreM
import Lean.Util.FoldConsts

/-! A second pass over theorem dependencies. Unlike the build log or a
sample of axiom queries, this visits the type and proof of every local
theorem. Load private olean parts. Do not use an imported axiom cache. -/
open Lean

namespace Audit

def localModule (n : Name) : IO Bool := do
  let path := (← IO.currentDir) / "out" / (n.toString.replace "." "/" ++ ".olean")
  unless ← path.pathExists do return false
  unless (← IO.FS.realPath path) == (← IO.FS.realPath (← findOLean n)) do
    throw (IO.userError s!"shadowed module {n}")
  return true

def check (env : Environment) : IO Unit := do
  let data := env.header.moduleData
  let names := env.header.moduleNames
  let mut roots := #[]
  let mut n := 0
  for i in [:names.size] do
    if ← localModule names[i]! then
      n := n+1
      for ci in data[i]!.constants do
        match ci with
        | .axiomInfo a => throw (IO.userError s!"local axiom {a.name}")
        | .thmInfo v => roots := roots.push v.name
        | _ => pure ()
  if n == 0 || roots.isEmpty then throw (IO.userError "empty theorem set")
  IO.println s!"Theorem records {roots.size}"
  let kernel := env.toKernelEnv
  let mut visited : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  let mut todo := roots
  while let some x := todo.back? do
    todo := todo.pop
    if visited.contains x then continue
    visited := visited.insert x
    let some c := kernel.find? x | throw (IO.userError s!"missing declaration {x}")
    if let .axiomInfo v := c then
      axioms := axioms.insert v.name
      unless [`propext, `Quot.sound, `Classical.choice].contains v.name do
        throw (IO.userError s!"unexpected dependency {v.name}")
    for y in c.getUsedConstantsAsSet do
      unless visited.contains y do todo := todo.push y
  IO.println s!"Visited declarations {visited.size}"
  IO.println s!"Axioms {axioms.toList}"
  IO.println s!"checked {n}"

end Audit

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args.isEmpty then throw (IO.userError "pass the target module")
  let mods := args.map (fun a => ({module := a.toName} : Import))
  let env ← importModules (loadExts := false) (level := .private) mods.toArray {} 0
  Audit.check env
