#!/bin/bash
# like gen_rp.sh, but replays the constants one at a time in declaration order and logs anon RSS
cd /home/user/erdos883/lean
for m in "$@"; do
  src=$(echo $m | tr . /).lean
  out=/home/user/erdos883/agents/v2/rp/$m.lean
  { echo "import Lean"; grep -E '^import ' $src;
    cat <<EOT
open Lean Elab Command
def anonKB : IO String := do
  let s ← IO.FS.readFile "/proc/self/status"
  return (s.splitOn "\n" |>.filter (·.startsWith "RssAnon")).headD "?"
#eval show CommandElabM Unit from do
  let start ← IO.monoMsNow
  let file ← findOLean \`$m
  let (md, _) ← readModuleData file
  for n in md.constNames do
    if (← getEnv).contains n then throwError "already present: {n}"
  let mp : Std.HashMap Name ConstantInfo := md.constNames.zip md.constants |>.foldl (fun m (n, ci) => m.insert n ci) {}
  -- topological order (dependencies first) over the module's own constants
  let mut order : Array Name := #[]
  let mut seen : NameSet := {}
  for n0 in md.constNames do
    let mut stack : List (Name × Bool) := [(n0, false)]
    while !stack.isEmpty do
      match stack with
      | [] => pure ()
      | (n, done) :: rest =>
        stack := rest
        if done then order := order.push n
        else if !seen.contains n then
          seen := seen.insert n
          stack := (n, true) :: stack
          if let some ci := mp[n]? then
            for d in ci.getUsedConstantsAsSet.toList do
              if mp.contains d && !seen.contains d then stack := (d, false) :: stack
  let h0 ← IO.FS.Handle.mk "/home/user/erdos883/agents/v2/rp_trace.txt" .append
  h0.putStrLn s!"== $m start, {← anonKB}"; h0.flush
  let mut kenv := (← getEnv).toKernelEnv
  let mut cnt := 0
  for n in order do
    let some ci := mp[n]? | continue
    if !(ci matches .thmInfo _ || ci matches .defnInfo _ || ci matches .opaqueInfo _ || ci matches .axiomInfo _) then
      throwError "non-def constant {n}; use gen_rp.sh"
    if ci matches .axiomInfo _ then throwError "AXIOM in module: {n}"
    let t0 ← IO.monoMsNow
    kenv ← kenv.replay (({} : Std.HashMap Name ConstantInfo).insert n ci)
    cnt := cnt + 1
    let dt := (← IO.monoMsNow) - t0
    let h ← IO.FS.Handle.mk "/home/user/erdos883/agents/v2/rp_trace.txt" .append
    h.putStrLn s!"{n}: {dt} ms, {← anonKB}"; h.flush
  if cnt != md.constNames.size then throwError "count mismatch {cnt} vs {md.constNames.size}"
  logInfo m!"OK $m: {cnt} constants replayed one by one in {(← IO.monoMsNow) - start} ms"
EOT
  } > $out
done
