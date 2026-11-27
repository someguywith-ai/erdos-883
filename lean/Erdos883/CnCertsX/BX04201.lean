import Erdos883.CnCertsX.BX04201C0

/-! Mode-P base for `[1, 4201]` (agent L13's generator, run by agent L11): the chunk checks chained into `BaseOK`.
`N = 1401`, `NT = 700`, `W = 3`, `W2 = 6`. -/

namespace Erdos883.CnX.BX04201

open Erdos883.Cn Erdos883.CnP Erdos883.CnP2

theorem pU1 : PrefE 4201 pU QU 1000 AU1 := pref_step pref_nil cU0
theorem pU2 : PrefE 4201 pU QU 1401 AU2 := pref_step pU1 cU1
theorem pT1 : PrefE 4201 pT QT 700 AT1 := pref_step pref_nil cT0

theorem ok : BaseOK 4201 1401 3 6 QU QT :=
  baseOK_of pU2 pT1 (by decide) (by decide) (by decide +kernel)

end Erdos883.CnX.BX04201
