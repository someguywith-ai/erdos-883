import Erdos883.MidCerts.B04801C0

/-! Mode-P base for `[1, 4801]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 1601`, `NT = 800`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.MidCerts.B04801

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 4801 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 4801 pU QU 1601 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 4801 pT QT 800 AT1 := pref_step pref_nil cT0

end Erdos883.MidCerts.B04801
