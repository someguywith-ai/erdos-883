import Erdos883.MidCerts.B06545C0

/-! Mode-P base for `[1, 6545]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 2182`, `NT = 1091`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.MidCerts.B06545

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 6545 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 6545 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 6545 pU QU 2182 AU3 := pref_step pU2 cU2
theorem pT1 : PrefE 6545 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 6545 pT QT 1091 AT2 := pref_step pT1 cT1

end Erdos883.MidCerts.B06545
