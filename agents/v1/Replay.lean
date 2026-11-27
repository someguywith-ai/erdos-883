import Lean
open Lean

/-- For each module M given on the command line: import M's direct imports,
then send every constant declared in M to the kernel again (lean4checker-style). -/
unsafe def checkModule (m : Name) : IO Unit := do
  let start ← IO.monoMsNow
  let envM ← importModules #[{module := m}] {} (loadExts := false)
  let some idx := envM.getModuleIdx? m | throw <| IO.userError s!"module {m} not found"
  let md := envM.header.moduleData[idx.toNat]!
  let imports := md.imports
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in md.constNames.zip md.constants do
    newConsts := newConsts.insert n ci
  let base ← importModules imports {} (loadExts := false)
  let _ ← base.toKernelEnv.replay newConsts
  let stop ← IO.monoMsNow
  IO.println s!"OK {m}: {newConsts.size} constants replayed in {(stop - start)} ms"
  (← IO.getStdout).flush

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mut bad := 0
  for a in args do
    let m := a.toName
    try checkModule m
    catch e =>
      IO.println s!"FAIL {m}: {e}"
      bad := bad + 1
  return bad
