import Lean
import Erdos883.CnMain
import Erdos883.CnLift
import Erdos883.CnPCerts.G0701
import Erdos883.CnPCerts.G0707
import Erdos883.CnPCerts.G0713
import Erdos883.CnPCerts.G0719
import Erdos883.CnPCerts.G0725
import Erdos883.CnPCerts.G0731
import Erdos883.CnPCerts.G0737
import Erdos883.CnPCerts.G0743
import Erdos883.CnPCerts.G0749
import Erdos883.CnPCerts.G0755
import Erdos883.CnPCerts.G0761
import Erdos883.CnPCerts.G0767
import Erdos883.CnPCerts.G0773
import Erdos883.CnPCerts.G0779
import Erdos883.CnPCerts.G0785
import Erdos883.CnPCerts.G0791
import Erdos883.CnPCerts.G0797
import Erdos883.CnPCerts.I0605
import Erdos883.CnPCerts.I0611
import Erdos883.CnPCerts.I0617
import Erdos883.CnPCerts.I0623
import Erdos883.CnPCerts.I0629
import Erdos883.CnPCerts.I0635
import Erdos883.CnPCerts.I0641
import Erdos883.CnPCerts.I0647
import Erdos883.CnPCerts.I0653
import Erdos883.CnPCerts.I0659
import Erdos883.CnPCerts.I0665
import Erdos883.CnPCerts.I0671
import Erdos883.CnPCerts.I0677
import Erdos883.CnPCerts.I0683
import Erdos883.CnPCerts.I0689
import Erdos883.CnPCerts.I0695
open Lean Elab Command
#eval show CommandElabM Unit from do
  let start ← IO.monoMsNow
  let file ← findOLean `Erdos883.CnPMain
  let (md, _) ← readModuleData file
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in md.constNames.zip md.constants do
    newConsts := newConsts.insert n ci
  -- none of M's constants may already be present in this environment
  for (n, _) in newConsts.toList do
    if (← getEnv).contains n then throwError "already present: {n}"
  let _ ← (← getEnv).toKernelEnv.replay newConsts
  logInfo m!"OK Erdos883.CnPMain: {newConsts.size} constants replayed in {(← IO.monoMsNow) - start} ms"
