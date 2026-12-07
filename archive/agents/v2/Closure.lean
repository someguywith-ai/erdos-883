import Erdos883.Main
import Erdos883.CnPMain
open Lean Elab Command

/-- transitive closure of constants used by `n` (types and values) -/
partial def closure (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := [root]
  while !stack.isEmpty do
    match stack with
    | [] => pure ()
    | n :: rest =>
      stack := rest
      if !seen.contains n then
        seen := seen.insert n
        if let some ci := env.find? n then
          for d in ci.getUsedConstantsAsSet.toList do
            if !seen.contains d then stack := d :: stack
  return seen

run_cmd do
  let env ← getEnv
  for root in [``Erdos883.CnP.mainConjectureUpTo_P800, ``Erdos883.Cn.mainConjectureUpTo_1700, ``Erdos883.erdos883_proved] do
    let s := closure env root
    let mods : Std.HashMap Name Nat := s.toList.foldl (fun m n =>
      match env.getModuleIdxFor? n with
      | some i => let mn := env.header.moduleNames[i.toNat]!; m.insert mn (m.getD mn 0 + 1)
      | none => m) {}
    let erd := mods.toList.filter (fun (m, _) => m.toString.startsWith "Erdos883")
    let certs2 := erd.filter (fun (m, _) => m.toString.startsWith "Erdos883.CnCerts2")
    let pcerts := erd.filter (fun (m, _) => m.toString.startsWith "Erdos883.CnPCerts")
    let cn1 := erd.filter (fun (m, _) => m.toString.startsWith "Erdos883.CnCerts.")
    let axs := s.toList.filter fun n => match env.find? n with | some (.axiomInfo _) => true | _ => false
    let opq := s.toList.filter fun n => match env.find? n with | some (.opaqueInfo _) => true | _ => false
    let unsafeOrPartial := s.toList.filter fun n => match env.find? n with
      | some ci => ci.isUnsafe || ci.isPartial | _ => false
    let nonCert := (erd.filter fun (m, _) => !(m.toString.startsWith "Erdos883.CnCerts" || m.toString.startsWith "Erdos883.CnPCerts" || m.toString.startsWith "Erdos883.Certs")).map (·.1)
    logInfo m!"{root}: {s.size} constants; Erdos883 modules {erd.length}; CnCerts2 modules {certs2.length}; CnPCerts modules {pcerts.length} {pcerts.map (·.1)}; CnCerts modules {cn1.length}; axioms {axs}; opaque {opq}; unsafe/partial {unsafeOrPartial}\n non-certificate Erdos883 modules used: {nonCert}"
