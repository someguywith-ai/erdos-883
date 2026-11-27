import Erdos883.MidCerts.B10000C0

/-! Mode-P base for `[1, 10000]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 3333`, `NT = 1667`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.MidCerts.B10000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 10000 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 10000 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 10000 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 10000 pU QU 3333 AU4 := pref_step pU3 cU3
theorem pT1 : PrefE 10000 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 10000 pT QT 1667 AT2 := pref_step pT1 cT1

end Erdos883.MidCerts.B10000
