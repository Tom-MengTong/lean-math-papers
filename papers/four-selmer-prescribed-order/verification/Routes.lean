import Lean.CoreM
import Lean.Util.FoldConsts

/-! Trace constants in the types and proofs of selected declarations
back through the local part of the dependency graph. Read private
declarations, including proofs hidden by the module system. -/
open Lean

namespace Routes

def localModule (n : Name) : IO Bool := do
  let path := (← IO.currentDir) / "out" / (n.toString.replace "." "/" ++ ".olean")
  unless ← path.pathExists do return false
  unless (← IO.FS.realPath path) == (← IO.FS.realPath (← findOLean n)) do
    throw (IO.userError s!"shadowed module {n}")
  return true

def inspect (env : Environment) (roots : List Name) : IO Unit := do
  let mut home : Std.HashMap Name Name := {}
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if ← localModule m then
      for ci in env.header.moduleData[i]!.constants do
        home := home.insert ci.name m
  let kernel := env.toKernelEnv
  for root in roots do
    unless home.contains root do throw (IO.userError s!"not local: {root}")
    let mut todo := #[root]
    let mut seen : Std.HashSet Name := {}
    let mut mods : NameSet := {}
    let mut num := 0
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some m := home[n]? | throw (IO.userError s!"missing {n}")
      mods := mods.insert m
      let some c := kernel.find? n | throw (IO.userError s!"unknown {n}")
      if c.isTheorem then num := num + 1
      for name in c.getUsedConstantsAsSet do
        if home.contains name && !seen.contains name then todo := todo.push name
    let sorted := mods.toList.map Name.toString |>.mergeSort
    IO.println s!"{root} {num} {sorted.length} {String.intercalate " " sorted}"
    (← IO.getStdout).flush

end Routes

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let top :: roots := args | throw (IO.userError "pass a module and declarations")
  if roots.isEmpty then throw (IO.userError "empty target list")
  let env ← importModules (loadExts := false) (level := .private) #[{module := top.toName}] {} 0
  Routes.inspect env (roots.map String.toName)
