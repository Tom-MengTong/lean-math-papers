import Lean.CoreM
import Lean.Replay
import Lean.Util.Sorry

open Lean

/- A driver for Lean 4.36's kernel replay API. This file is run as a
program, never imported by the proofs. As in LeanChecker.replayFromImports,
use the most private part of each compiled module. Keep local modules out
of the imported environment, then replay each into the previous result. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let [root] := args | throw (IO.userError "expected the root module name")
  let mut expected : NameSet := {}
  for file in (← (System.FilePath.mk root).readDir) do
    if file.path.extension == some "lean" then
      expected := expected.insert (Name.str root.toName (file.fileName.dropEnd 5).toString)
  if expected.isEmpty then throw (IO.userError s!"no source modules under {root}")
  let mut seen : NameSet := {}
  let mut deps : Array Import := #[]
  let mut pending : List (Name × Bool) := [(root.toName, false)]
  let mut loaded : Std.HashMap Name ModuleData := {}
  let mut plan := #[]
  repeat
    let (m,finish)::rest := pending | break
    pending := rest
    if seen.contains m then continue
    if finish then
      seen := seen.insert m
      plan := plan.push m
      continue
    if m != root.toName && !expected.contains m then
      throw (IO.userError s!"missing source for {m}")
    if loaded.contains m then throw (IO.userError s!"cycle at {m}")
    let path ← findOLean m
    let parts ← readModuleDataParts #[path, OLeanLevel.server.adjustFileName path,
      OLeanLevel.private.adjustFileName path]
    if h : parts.size ≠ 3 then throw (IO.userError s!"incomplete module {m}")
    else
      loaded := loaded.insert m (parts[2]'(by omega)).1
      pending := (m, true) :: pending
      for i in (parts[0]'(by omega)).1.imports do
        if i.module.getRoot == root.toName then
          pending := (i.module, false) :: pending
        else if !deps.contains i then deps := deps.push i
  for m in expected do
    if !seen.contains m then throw (IO.userError s!"{m} is absent from {root}'s imports")
  IO.println s!"{plan.size} local modules including the root, {deps.size} external imports"
  let (_, state) ← (importModulesCore deps).run
  let env ← finalizeImport state deps {} 0 false false (isModule := true)
  for m in env.header.moduleNames do
    if m.getRoot == root.toName then throw (IO.userError s!"unexpected imported module {m}")
  let mut current := env.toKernelEnv
  let mut total := 0
  let mut skipped := 0
  for m in plan do
    let some data := loaded[m]? | throw (IO.userError s!"missing {m}")
    let mut decls : Std.HashMap Name ConstantInfo := {}
    if data.constNames.size != data.constants.size then throw (IO.userError s!"bad table in {m}")
    for n in data.constNames, c in data.constants do
      if n != c.name || decls.contains n then throw (IO.userError s!"bad constant name {n}")
      if c.isAxiom then throw (IO.userError s!"local axiom {n}")
      if c.type.hasSorry || (c.value? true).any Expr.hasSorry then
        throw (IO.userError s!"placeholder in {n}")
      if c.isUnsafe || c.isPartial then skipped := skipped + 1 else total := total + 1
      decls := decls.insert n c
    current ← current.replay decls
    IO.println s!"replayed {m} ({decls.size})"
    (← IO.getStdout).flush
  IO.println s!"Kernel replayed {total} safe declarations in {plan.size} modules"
  IO.println s!"Lean excluded {skipped} unsafe or partial declarations"
