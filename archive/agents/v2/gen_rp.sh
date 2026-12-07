#!/bin/bash
# generate agents/v2/rp/<Module>.lean: imports = M's direct imports (+ Lean); replays M's constants
cd /home/user/erdos883/lean
for m in "$@"; do
  src=$(echo $m | tr . /).lean
  out=/home/user/erdos883/agents/v2/rp/$m.lean
  { echo "import Lean"; grep -E '^import ' $src;
    cat <<EOT
open Lean Elab Command
#eval show CommandElabM Unit from do
  let start ← IO.monoMsNow
  let file ← findOLean \`$m
  let (md, _) ← readModuleData file
  let mut newConsts : Std.HashMap Name ConstantInfo := {}
  for (n, ci) in md.constNames.zip md.constants do
    newConsts := newConsts.insert n ci
  -- none of M's constants may already be present in this environment
  for (n, _) in newConsts.toList do
    if (← getEnv).contains n then throwError "already present: {n}"
  let _ ← (← getEnv).toKernelEnv.replay newConsts
  logInfo m!"OK $m: {newConsts.size} constants replayed in {(← IO.monoMsNow) - start} ms"
EOT
  } > $out
done
