import Erdos883.CnCertsX.BX06901C0

/-! Mode-P base for `[1, 6901]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 2301`, `NT = 1150`, `W = 4`, `W2 = 7`. -/

namespace Erdos883.CnX.BX06901

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 6901 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 6901 pU QU 2000 AU2 := pref_step pU1 cU1
theorem pU3 : PrefE 6901 pU QU 2301 AU3 := pref_step pU2 cU2
theorem pT1 : PrefE 6901 pT QT 1000 AT1 := pref_step pref_nil cT0
theorem pT2 : PrefE 6901 pT QT 1150 AT2 := pref_step pT1 cT1

theorem ok : BaseOK 6901 2301 4 7 QU QT :=
  baseOK_of pU3 pT2 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX06901
