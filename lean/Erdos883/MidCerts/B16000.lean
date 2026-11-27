import Erdos883.MidCerts.B16000C0
import Erdos883.MidCerts.B16000C1

/-! Mode-P base for `[1, 16000]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 5333`, `NT = 2667`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.MidCerts.B16000

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 16000 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 16000 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 16000 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 16000 pU QU 4000 AU4 := pref_step pU3 cU3
theorem pU5 : PrefE 16000 pU QU 5000 AU5 := pref_step pU4 cU4
theorem pU6 : PrefE 16000 pU QU 5333 AU6 := pref_step pU5 cU5
theorem pT1 : PrefE 16000 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 16000 pT QT 2000 AT2 := pref_step pT1 cT1
theorem pT3 : PrefE 16000 pT QT 2667 AT3 := pref_step pT2 cT2

end Erdos883.MidCerts.B16000
