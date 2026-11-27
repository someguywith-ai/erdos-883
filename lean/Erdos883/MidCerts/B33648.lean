import Erdos883.MidCerts.B33648C0
import Erdos883.MidCerts.B33648C1
import Erdos883.MidCerts.B33648C2

/-! Mode-P base for `[1, 33648]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 11216`, `NT = 5608`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.MidCerts.B33648

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 33648 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 33648 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 33648 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 33648 pU QU 4000 AU4 := pref_step pU3 cU3
theorem pU5 : PrefE 33648 pU QU 5000 AU5 := pref_step pU4 cU4
theorem pU6 : PrefE 33648 pU QU 6000 AU6 := pref_step pU5 cU5
theorem pU7 : PrefE 33648 pU QU 7000 AU7 := pref_step pU6 cU6
theorem pU8 : PrefE 33648 pU QU 8000 AU8 := pref_step pU7 cU7
theorem pU9 : PrefE 33648 pU QU 9000 AU9 := pref_step pU8 cU8
theorem pU10 : PrefE 33648 pU QU 10000 AU10 := pref_step pU9 cU9
theorem pU11 : PrefE 33648 pU QU 11000 AU11 := pref_step pU10 cU10
theorem pU12 : PrefE 33648 pU QU 11216 AU12 := pref_step pU11 cU11
theorem pT1 : PrefE 33648 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 33648 pT QT 2000 AT2 := pref_step pT1 cT1
theorem pT3 : PrefE 33648 pT QT 3000 AT3 := pref_step pT2 cT2
theorem pT4 : PrefE 33648 pT QT 4000 AT4 := pref_step pT3 cT3
theorem pT5 : PrefE 33648 pT QT 5000 AT5 := pref_step pT4 cT4
theorem pT6 : PrefE 33648 pT QT 5608 AT6 := pref_step pT5 cT5

end Erdos883.MidCerts.B33648
