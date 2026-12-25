import Lean.Replay

/-!
Run with `lake env lean --run Replay.lean`. Replay all project declarations
together in a fresh environment containing only the external imports.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `ConvexGraph}] {}
  let mut deps : Array Import := #[]
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in src.header.moduleNames, data in src.header.moduleData do
    if (`ConvexGraph).isPrefixOf mod then
      count := count + 1
      for imp in data.imports do
        if !(`ConvexGraph).isPrefixOf imp.module && !(deps.any (·.module == imp.module)) then
          deps := deps.push imp
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then
          throw <| IO.userError s!"Cannot replay {ci.name}"
        if let some prev := cs[ci.name]? then
          unless prev.type == ci.type do
            throw <| IO.userError s!"Conflicting types for {ci.name}"
          IO.println s!"Shared declaration {ci.name} in {mod}"
        cs := cs.insert ci.name ci
  if cs.isEmpty then throw <| IO.userError "No project declarations found"
  let base ← importModules deps {}
  for mod in base.header.moduleNames do
    if (`ConvexGraph).isPrefixOf mod then
      throw <| IO.userError s!"Unexpected project dependency in base environment: {mod}"
  let checked ← base.replay cs
  for (n, _) in cs.toList do
    if (checked.toKernelEnv.find? n).isNone then throw <| IO.userError s!"Missing after replay: {n}"
  IO.println s!"Kernel replay passed for {cs.size} distinct declaration names from {count} project modules."
