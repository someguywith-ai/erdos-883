import Erdos883.CnP2Certs.B30001C0
import Erdos883.CnP2Certs.B30001C1

/-! Mode-P base for `[1, 30001]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 10001`, `NT = 5000`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.CnP2.B30001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 30001 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 30001 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 30001 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 30001 pU QU 4000 AU4 := pref_step pU3 cU3
theorem pU5 : PrefE 30001 pU QU 5000 AU5 := pref_step pU4 cU4
theorem pU6 : PrefE 30001 pU QU 6000 AU6 := pref_step pU5 cU5
theorem pU7 : PrefE 30001 pU QU 7000 AU7 := pref_step pU6 cU6
theorem pU8 : PrefE 30001 pU QU 8000 AU8 := pref_step pU7 cU7
theorem pU9 : PrefE 30001 pU QU 9000 AU9 := pref_step pU8 cU8
theorem pU10 : PrefE 30001 pU QU 10000 AU10 := pref_step pU9 cU9
theorem pU11 : PrefE 30001 pU QU 10001 AU11 := pref_step pU10 cU10
theorem pT1 : PrefE 30001 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 30001 pT QT 2000 AT2 := pref_step pT1 cT1
theorem pT3 : PrefE 30001 pT QT 3000 AT3 := pref_step pT2 cT2
theorem pT4 : PrefE 30001 pT QT 4000 AT4 := pref_step pT3 cT3
theorem pT5 : PrefE 30001 pT QT 5000 AT5 := pref_step pT4 cT4

theorem ok : BaseOK 30001 10001 4 7 QU QT :=
  baseOK_of pU11 pT5 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnP2.B30001
