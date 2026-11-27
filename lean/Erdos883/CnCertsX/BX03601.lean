import Erdos883.CnCertsX.BX03601C0

/-! Mode-P base for `[1, 3601]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1201`, `NT = 600`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.CnX.BX03601

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 3601 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 3601 pU QU 1201 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 3601 pT QT 600 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 3601 1201 3 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX03601
