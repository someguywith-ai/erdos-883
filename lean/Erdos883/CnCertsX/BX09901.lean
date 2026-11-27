import Erdos883.CnCertsX.BX09901C0

/-! Mode-P base for `[1, 9901]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 3301`, `NT = 1650`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.CnX.BX09901

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 9901 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 9901 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 9901 pU QU 3000 AU3 := pref_step pU2 cU2
theorem pU4 : PrefE 9901 pU QU 3301 AU4 := pref_step pU3 cU3
theorem pT1 : PrefE 9901 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 9901 pT QT 1650 AT2 := pref_step pT1 cT1

theorem ok : BaseOK 9901 3301 4 7 QU QT :=
  baseOK_of pU4 pT2 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX09901
