import Erdos883.MidCerts.I04801
open Erdos883.Mid Erdos883.Asym.Box Erdos883.MidCerts.I04801
#eval [(15, 12, (Kind.TU, 3, false)), (16, 12, (Kind.TU, 2, false)), (17,12,(Kind.TU,2,true)), (18,25,(Kind.TU,11,false)), (19,25,(Kind.TU,11,false))].map fun (ic, M, o) =>
  (buildExplicit ⟨mdl, I.u1, M, I.THR⟩ (boxBp I 14 0 ic) o.1 o.2.1 o.2.2).map (fun b => ((fastSlackI I b * I.q1 : ℚ).floor, (slackI I b * I.q1).floor, sideOK I b, b.items.length))
