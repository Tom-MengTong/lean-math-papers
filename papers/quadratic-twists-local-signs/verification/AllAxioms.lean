import LocalSigns
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut mods : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut direct : Nat := 0
  let mut axs : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`LocalSigns).isPrefixOf mod then
      mods := mods + 1
      for name in data.constNames do
        let some ci := env.find? name | throwError "missing {name}"
        decls := decls + 1
        if let .thmInfo _ := ci then thms := thms + 1
        if let .axiomInfo _ := ci then direct := direct + 1
        for ax in ← collectAxioms name do
          axs := axs.insert ax
          unless [`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "unexpected axiom {ax} in {name}"
  logInfo m!"modules {mods}, declarations {decls}, thmInfo {thms}, axiomInfo {direct}, axioms {axs.toList}"
