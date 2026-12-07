import Erdos883.CnMain
import Erdos883.Sieve
import Erdos883.SieveW
open Erdos883
-- type ascription against the canonical Defs constant, fully qualified
example : _root_.Erdos883.MainConjectureUpTo 600 := _root_.Erdos883.Cn.mainConjectureUpTo_600
example : _root_.Erdos883.MainConjectureUpTo 500 := _root_.Erdos883.Cn.mainConjectureUpTo_500
example : _root_.Erdos883.MainConjectureUpTo 53 := _root_.Erdos883.mainConjectureUpTo_53
#check (_root_.Erdos883.Cn.mainConjectureUpTo_600 : _root_.Erdos883.MainConjectureUpTo 600)
#print Erdos883.MainConjectureUpTo
#print Erdos883.HasCycle
#print Erdos883.f
#print axioms Erdos883.Cn.mainConjectureUpTo_600
#print axioms Erdos883.Cn.mainConjectureUpTo_500
#print axioms Erdos883.mainConjectureUpTo_53
#print axioms Erdos883.Cn.cnCheck_sound
#print axioms Erdos883.Cn.upTo_succ_prime
#print axioms Erdos883.Cn.upTo_succ_top
#print axioms Erdos883.Cn.upTo_succ_nonunit
-- which module declares the theorem / defs
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for n in [``Erdos883.MainConjectureUpTo, ``Erdos883.HasCycle, ``Erdos883.f, ``Erdos883.Cn.mainConjectureUpTo_600, ``Erdos883.Good] do
    let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!)
    IO.println s!"{n} : {m}"
