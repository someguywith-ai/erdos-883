import Erdos883.Main
import Erdos883.CnPMain
open Lean Meta Elab Command

-- explicit ascriptions to the canonical definitions
example : _root_.Erdos883.MainConjectureUpTo 1700 := @_root_.Erdos883.Cn.mainConjectureUpTo_1700
example : _root_.Erdos883.MainConjectureUpTo 1700 := @_root_.Erdos883.erdos883_upTo_1700
example : _root_.Erdos883.MainConjectureUpTo 800 := @_root_.Erdos883.CnP.mainConjectureUpTo_P800
example : _root_.Erdos883.MainConjectureUpTo 600 := @_root_.Erdos883.erdos883_upTo_600
example : _root_.Erdos883.MainConjectureAt 1 := @_root_.Erdos883.erdos883_triangle

#print _root_.Erdos883.MainConjectureUpTo
#print _root_.Erdos883.HasCycle
#print _root_.Erdos883.f
#check @_root_.Erdos883.erdos883_proved

run_cmd liftTermElabM do
  let env ← getEnv
  -- defining modules
  for n in [``Erdos883.MainConjectureUpTo, ``Erdos883.MainConjectureAt, ``Erdos883.HasCycle, ``Erdos883.f,
            ``Erdos883.MainConjecture, ``Erdos883.Cn.mainConjectureUpTo_1700, ``Erdos883.CnP.mainConjectureUpTo_P800,
            ``Erdos883.erdos883_proved, ``Erdos883.erdos883_upTo_1700] do
    let some idx := env.getModuleIdxFor? n | logInfo m!"{n}: NOT FOUND / local"
    logInfo m!"{n} defined in {env.header.moduleNames[idx.toNat]!}"
  -- shadowing: any other constant whose last component is one of these names
  let targets := ["MainConjectureUpTo", "MainConjectureAt", "MainConjecture", "HasCycle", "f", "coprimeAdj", "units"]
  let mut hits : Array Name := #[]
  for (n, _) in env.constants.toList do
    match n with
    | .str p s => if targets.contains s && (p.toString.startsWith "Erdos883") then hits := hits.push n
    | _ => pure ()
  logInfo m!"constants named like canonical defs under Erdos883: {hits}"
  -- syntactic type equality with the canonical statement
  for (thm, N) in [(``Erdos883.Cn.mainConjectureUpTo_1700, 1700), (``Erdos883.erdos883_upTo_1700, 1700),
                   (``Erdos883.CnP.mainConjectureUpTo_P800, 800), (``Erdos883.Cn.mainConjectureUpTo_600, 600)] do
    let ci ← getConstInfo thm
    let expected ← Elab.Term.elabTerm (← `(_root_.Erdos883.MainConjectureUpTo $(Syntax.mkNumLit (toString N)))) none
    let expected ← instantiateMVars expected
    logInfo m!"{thm}: type syntactically == canonical MainConjectureUpTo {N}: {ci.type == expected}; type = {ci.type}"

#print axioms Erdos883.Cn.mainConjectureUpTo_1700
#print axioms Erdos883.erdos883_upTo_1700
#print axioms Erdos883.erdos883_proved
#print axioms Erdos883.CnP.mainConjectureUpTo_P800
#print axioms Erdos883.Cn.leaf2_eq
#print axioms Erdos883.Cn.chkM_of_chkM2
#print axioms Erdos883.Cn.primeB_sound
#print axioms Erdos883.Cn.mem_of_strip
#print axioms Erdos883.Cn.hc_le_sum
#print axioms Erdos883.Cn.h1_ofF
#print axioms Erdos883.Cn.h2_ofF
#print axioms Erdos883.Cn.h3_ofF
#print axioms Erdos883.Cn.h4_ofF
#print axioms Erdos883.Cn.h5_ofF
#print axioms Erdos883.Cn.validB_of_validB3
#print axioms Erdos883.Cn.swarGood_sound
#print axioms Erdos883.Cn.leaf3_sound
#print axioms Erdos883.Cn.chkT3_sound
#print axioms Erdos883.Cn.statement_one_m3
#print axioms Erdos883.Cn.statement_of_parts3
#print axioms Erdos883.Cn.N1698.top
#print axioms Erdos883.Cn.N1691.statement
#print axioms Erdos883.CnP.cnCheckP_sound
#print axioms Erdos883.CnP.leafP_sound
#print axioms Erdos883.CnP.leafG_sound
#print axioms Erdos883.CnP.boxOK_of_chkG
#print axioms Erdos883.CnP.statement_of_boxOK
#print axioms Erdos883.CnP.rhoAB_sound
#print axioms Erdos883.CnP.checkLo_sound
#print axioms Erdos883.CnP.G0797.statement
#print axioms Erdos883.CnP.I0605.statement
