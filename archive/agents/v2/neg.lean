import Lean
open Lean Elab Command
-- negative control: a theorem claiming 2 + 2 = 5 with proof `rfl` (Eq.refl 4) must be rejected by replay
#eval show CommandElabM Unit from do
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) (mkNatLit 4) (mkNatLit 5)
  let val := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 4)
  let ci := ConstantInfo.thmInfo { name := `bogus, levelParams := [], type := ty, value := val }
  let m : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert `bogus ci
  try
    let _ ← (← getEnv).toKernelEnv.replay m
    logInfo "NEGATIVE CONTROL FAILED: bogus accepted"
  catch e => logInfo m!"negative control OK, rejected: {e.toMessageData}"
