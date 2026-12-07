import Lean
import Erdos883.Defs
import Erdos883.TheoremP
import Erdos883.Bridge
import Erdos883.Domination
import Erdos883.Sieve
import Erdos883.SieveW
import Erdos883.UpToN84
import Erdos883.CnMain
open Lean Elab Command
#eval show CommandElabM Unit from do
  let start ← IO.monoMsNow
  let file ← findOLean `Erdos883.Main
  let (md, _) ← readModuleData file
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in md.constNames.zip md.constants do
    newConsts := newConsts.insert n ci
  -- none of M's constants may already be present in this environment
  for (n, _) in newConsts.toList do
    if (← getEnv).contains n then throwError "already present: {n}"
  let _ ← (← getEnv).toKernelEnv.replay newConsts
  logInfo m!"OK Erdos883.Main: {newConsts.size} constants replayed in {(← IO.monoMsNow) - start} ms"
