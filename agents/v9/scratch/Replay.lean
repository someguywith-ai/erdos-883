import Lean
open Lean

/-! Independent kernel replay of the dependency closure of `Erdos883.erdos883`.

Usage: `Replay <selFile> [--tamper NAME]`
* loads `Erdos883.Final` once;
* computes the full constant-dependency closure `D` of `Erdos883.erdos883`;
* reports every axiom / opaque / unsafe / partial constant in `D`;
* builds a kernel environment from scratch containing (UNCHECKED) every constant of `D`
  that is NOT in a selected module, then re-adds `Quot` through the kernel and replays
  (CHECKED, via `Kernel.Environment.replay`) every constant of `D` lying in a selected module,
  module by module in import order.
* `--tamper NAME`: negative control: NAME's type is replaced by `False` before replay. -/

@[extern "lean_environment_add"]
opaque kenvAdd (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment

partial def closureLoop (env : Environment) (stack : Array Name) (seen : NameSet) :
    IO NameSet := do
  if stack.isEmpty then return seen
  let n := stack.back!
  let stack := stack.pop
  if seen.contains n then return ← closureLoop env stack seen
  let seen := seen.insert n
  match env.find? n with
  | none => throw <| IO.userError s!"missing constant {n}"
  | some ci =>
    let mut st := stack
    for m in ci.getUsedConstantsAsSet do
      unless seen.contains m do st := st.push m
    closureLoop env st seen

def out (s : String) : IO Unit := do
  IO.println s; (← IO.getStdout).flush

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let selFile := args[0]!
  let tamper : Option Name := match args with
    | [_, "--tamper", t] => some t.toName
    | _ => none
  let sel := (← IO.FS.lines selFile).filter (· ≠ "") |>.map String.toName
  let selSet : NameSet := sel.foldl (·.insert ·) {}
  let t0 ← IO.monoMsNow
  let env ← importModules #[{module := `Erdos883.Final}] {} 0 (loadExts := false)
  out s!"imported in {(← IO.monoMsNow) - t0} ms; modules: {env.header.moduleNames.size}; constants: {env.constants.toList.length}"
  let root := `Erdos883.erdos883
  let D ← closureLoop env #[root] {}
  out s!"dependency closure of {root}: {D.size} constants"
  let modNames := env.header.moduleNames
  let modOf (n : Name) : Name :=
    match env.getModuleIdxFor? n with
    | some i => modNames[i.toNat]!
    | none => `«<main>»
  -- report trust-relevant constants in D
  let mut nErdos := 0
  let mut erdosMods : NameSet := {}
  for n in D do
    let ci := (env.find? n).get!
    let m := modOf n
    if (`Erdos883).isPrefixOf m then
      nErdos := nErdos + 1
      erdosMods := erdosMods.insert m
    match ci with
    | .axiomInfo v => out s!"AXIOM in closure: {n} (unsafe={v.isUnsafe}) from {m}"
    | .opaqueInfo v => if (`Erdos883).isPrefixOf m then out s!"OPAQUE (Erdos883) in closure: {n} unsafe={v.isUnsafe}"
    | _ => pure ()
    if ci.isUnsafe then out s!"UNSAFE in closure: {n} from {m}"
    if ci.isPartial then out s!"PARTIAL in closure: {n} from {m}"
  out s!"closure constants from Erdos883.* modules: {nErdos} in {erdosMods.size} modules"
  for m in sel do
    unless modNames.contains m do throw <| IO.userError s!"selected module not imported: {m}"
  -- S := constants of D in selected modules, closed under inductive families
  let mut S : NameSet := {}
  for n in D do
    if selSet.contains (modOf n) then S := S.insert n
  for _ in [0:3] do
    let mut S' := S
    for n in S do
      let ci := (env.find? n).get!
      let inds : List Name := match ci with
        | .inductInfo v => v.all
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all
        | _ => []
      for i in inds do
        S' := S'.insert i
        if let some (.inductInfo iv) := env.find? i then
          for a in iv.all do S' := S'.insert a
          for c in iv.ctors do S' := S'.insert c
          if env.contains (i ++ `rec) then S' := S'.insert (i ++ `rec)
          for k in [1:20] do
            let r := i ++ Name.mkSimple s!"rec_{k}"
            if env.contains r then S' := S'.insert r
    S := S'
  -- base closure D' = closure(D ∪ S)
  let D' ← closureLoop env (S.toArray) D
  out s!"checked set S: {S.size} constants; base (unchecked) set: {D'.size - S.size} constants"
  let quotNames : List Name := [`Quot, `Quot.mk, `Quot.lift, `Quot.ind]
  let mut kenv := (← mkEmptyEnvironment).toKernelEnv
  for n in D' do
    unless S.contains n || quotNames.contains n do
      kenv := kenvAdd kenv (env.find? n).get!
  -- Quot via the kernel
  let qmap : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert `Quot (env.find? `Quot).get!
  kenv ← kenv.replay qmap
  out "Quot re-added through kernel"
  -- group S by module, in import order
  let mut byMod : Std.HashMap Name (Array Name) := {}
  for n in S do
    let m := modOf n
    byMod := byMod.insert m ((byMod.getD m #[]).push n)
  let mut total := 0
  for m in modNames do
    let some names := byMod[m]? | continue
    let mut newC : Std.HashMap Name ConstantInfo := {}
    for n in names do
      let mut ci := (env.find? n).get!
      if tamper == some n then
        match ci with
        | .thmInfo v => ci := .thmInfo { v with type := mkConst ``False }; out s!"TAMPERED {n}"
        | .defnInfo v => ci := .defnInfo { v with type := mkConst ``False }; out s!"TAMPERED {n}"
        | _ => pure ()
      newC := newC.insert n ci
    let t1 ← IO.monoMsNow
    try
      kenv ← kenv.replay newC
    catch e =>
      out s!"KERNEL REJECTED in module {m}: {e}"
      return 1
    total := total + names.size
    out s!"OK {m}: {names.size} constants replayed in {(← IO.monoMsNow) - t1} ms"
  -- sanity: root present and identical
  match kenv.find? root, env.find? root with
  | some a, some b => out s!"root in replayed env: {a.name}; type identical: {a.type == b.type}"
  | _, _ => out "root missing from replayed env"
  out s!"DONE: {total} constants replayed through the kernel; total {(← IO.monoMsNow) - t0} ms"
  return 0
