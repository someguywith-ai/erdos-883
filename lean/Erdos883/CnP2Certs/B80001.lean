import Erdos883.CnP2Certs.B80001C0
import Erdos883.CnP2Certs.B80001C1
import Erdos883.CnP2Certs.B80001C2
import Erdos883.CnP2Certs.B80001C3
import Erdos883.CnP2Certs.B80001C4
import Erdos883.CnP2Certs.B80001C5
import Erdos883.CnP2Certs.B80001C6
import Erdos883.CnP2Certs.B80001C7
import Erdos883.CnP2Certs.B80001C8
import Erdos883.CnP2Certs.B80001C9
import Erdos883.CnP2Certs.B80001C10

/-! Mode-P base for `[1, 80001]` (agent L13): the chunk checks chained into `BaseOK`.
`N = 26667`, `NT = 13334`, `W = 4`, `W2 = 8`. -/

namespace Erdos883.CnP2.B80001

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 80001 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 80001 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 80001 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 80001 pU QU 4000 AU4 := pref_step pU3 cU3
theorem pU5 : PrefE 80001 pU QU 5000 AU5 := pref_step pU4 cU4
theorem pU6 : PrefE 80001 pU QU 6000 AU6 := pref_step pU5 cU5
theorem pU7 : PrefE 80001 pU QU 7000 AU7 := pref_step pU6 cU6
theorem pU8 : PrefE 80001 pU QU 8000 AU8 := pref_step pU7 cU7
theorem pU9 : PrefE 80001 pU QU 9000 AU9 := pref_step pU8 cU8
theorem pU10 : PrefE 80001 pU QU 10000 AU10 := pref_step pU9 cU9
theorem pU11 : PrefE 80001 pU QU 11000 AU11 := pref_step pU10 cU10
theorem pU12 : PrefE 80001 pU QU 12000 AU12 := pref_step pU11 cU11
theorem pU13 : PrefE 80001 pU QU 13000 AU13 := pref_step pU12 cU12
theorem pU14 : PrefE 80001 pU QU 14000 AU14 := pref_step pU13 cU13
theorem pU15 : PrefE 80001 pU QU 15000 AU15 := pref_step pU14 cU14
theorem pU16 : PrefE 80001 pU QU 16000 AU16 := pref_step pU15 cU15
theorem pU17 : PrefE 80001 pU QU 17000 AU17 := pref_step pU16 cU16
theorem pU18 : PrefE 80001 pU QU 18000 AU18 := pref_step pU17 cU17
theorem pU19 : PrefE 80001 pU QU 19000 AU19 := pref_step pU18 cU18
theorem pU20 : PrefE 80001 pU QU 20000 AU20 := pref_step pU19 cU19
theorem pU21 : PrefE 80001 pU QU 21000 AU21 := pref_step pU20 cU20
theorem pU22 : PrefE 80001 pU QU 22000 AU22 := pref_step pU21 cU21
theorem pU23 : PrefE 80001 pU QU 23000 AU23 := pref_step pU22 cU22
theorem pU24 : PrefE 80001 pU QU 24000 AU24 := pref_step pU23 cU23
theorem pU25 : PrefE 80001 pU QU 25000 AU25 := pref_step pU24 cU24
theorem pU26 : PrefE 80001 pU QU 26000 AU26 := pref_step pU25 cU25
theorem pU27 : PrefE 80001 pU QU 26667 AU27 := pref_step pU26 cU26
theorem pT1 : PrefE 80001 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 80001 pT QT 2000 AT2 := pref_step pT1 cT1
theorem pT3 : PrefE 80001 pT QT 3000 AT3 := pref_step pT2 cT2
theorem pT4 : PrefE 80001 pT QT 4000 AT4 := pref_step pT3 cT3
theorem pT5 : PrefE 80001 pT QT 5000 AT5 := pref_step pT4 cT4
theorem pT6 : PrefE 80001 pT QT 6000 AT6 := pref_step pT5 cT5
theorem pT7 : PrefE 80001 pT QT 7000 AT7 := pref_step pT6 cT6
theorem pT8 : PrefE 80001 pT QT 8000 AT8 := pref_step pT7 cT7
theorem pT9 : PrefE 80001 pT QT 9000 AT9 := pref_step pT8 cT8
theorem pT10 : PrefE 80001 pT QT 10000 AT10 := pref_step pT9 cT9
theorem pT11 : PrefE 80001 pT QT 11000 AT11 := pref_step pT10 cT10
theorem pT12 : PrefE 80001 pT QT 12000 AT12 := pref_step pT11 cT11
theorem pT13 : PrefE 80001 pT QT 13000 AT13 := pref_step pT12 cT12
theorem pT14 : PrefE 80001 pT QT 13334 AT14 := pref_step pT13 cT13

theorem ok : BaseOK 80001 26667 4 8 QU QT :=
  baseOK_of pU27 pT14 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnP2.B80001
